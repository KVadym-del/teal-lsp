//! Workspace model: files, open-buffer overlays, `tlconfig.lua`, module
//! resolution and the index of globals declared across the workspace.

use std::cell::RefCell;
use std::collections::HashMap;
use std::path::{Component, Path, PathBuf};
use std::rc::Rc;

use crate::check::Host;
use crate::syntax::ast::{ExprKind, StmtKind, TableItem};
use crate::syntax::parse;

#[derive(Clone, Debug, Default)]
pub struct TlConfig {
    pub source_dir: Option<String>,
    pub include_dir: Vec<String>,
    pub global_env_def: Vec<String>,
}

pub struct Workspace {
    pub roots: Vec<PathBuf>,
    configs: Vec<(PathBuf, TlConfig)>,
    overlays: HashMap<PathBuf, Rc<str>>,
    disk_cache: RefCell<HashMap<PathBuf, Option<Rc<str>>>>,
    global_index: RefCell<Option<HashMap<String, PathBuf>>>,
    lua_path_dirs: Vec<PathBuf>,
}

const SKIP_DIRS: &[&str] = &[
    ".git",
    ".hg",
    ".svn",
    "node_modules",
    "target",
    ".luarocks",
    ".cache",
];
const MAX_FILES: usize = 20_000;

/// Normalizes a path so that it can be used as a map key: lexically resolves
/// `.`/`..`, strips `\\?\` and uppercases Windows drive letters.
pub fn norm_path(p: &Path) -> PathBuf {
    let s = p.to_string_lossy();
    let s = s.strip_prefix(r"\\?\").unwrap_or(&s);
    let mut out = PathBuf::new();
    for c in Path::new(s).components() {
        match c {
            Component::ParentDir => {
                if !out.pop() {
                    out.push("..");
                }
            }
            Component::CurDir => {}
            Component::Prefix(pre) => {
                let t = pre.as_os_str().to_string_lossy();
                let mut chars: Vec<char> = t.chars().collect();
                if chars.len() >= 2 && chars[1] == ':' {
                    chars[0] = chars[0].to_ascii_uppercase();
                }
                out.push(chars.into_iter().collect::<String>());
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

impl Workspace {
    pub fn new(roots: Vec<PathBuf>) -> Workspace {
        let roots: Vec<PathBuf> = roots.iter().map(|r| norm_path(r)).collect();
        let mut ws = Workspace {
            roots: Vec::new(),
            configs: Vec::new(),
            overlays: HashMap::new(),
            disk_cache: RefCell::new(HashMap::new()),
            global_index: RefCell::new(None),
            lua_path_dirs: lua_path_dirs(),
        };
        ws.set_roots(roots);
        ws
    }

    pub fn set_roots(&mut self, roots: Vec<PathBuf>) {
        self.roots = roots;
        self.reload_configs();
    }

    pub fn reload_configs(&mut self) {
        self.configs = self
            .roots
            .iter()
            .filter_map(|r| {
                let text = std::fs::read_to_string(r.join("tlconfig.lua")).ok()?;
                Some((r.clone(), parse_tlconfig(&text)))
            })
            .collect();
        self.invalidate_index();
    }

    pub fn set_overlay(&mut self, path: &Path, text: Rc<str>) {
        let path = norm_path(path);
        let ends_tl = path.extension().is_some_and(|e| e == "tl");
        let changed_globals = ends_tl && text.contains("global");
        self.overlays.insert(path, text);
        if changed_globals {
            self.invalidate_index();
        }
    }

    pub fn remove_overlay(&mut self, path: &Path) {
        let path = norm_path(path);
        self.overlays.remove(&path);
        self.disk_cache.borrow_mut().remove(&path);
    }

    pub fn overlay(&self, path: &Path) -> Option<Rc<str>> {
        self.overlays.get(path).cloned()
    }

    pub fn overlay_paths(&self) -> Vec<PathBuf> {
        self.overlays.keys().cloned().collect()
    }

    /// Called when files change on disk.
    pub fn file_changed(&mut self, path: &Path) {
        let path = norm_path(path);
        if path.file_name().is_some_and(|n| n == "tlconfig.lua") {
            self.reload_configs();
        }
        self.disk_cache.borrow_mut().remove(&path);
        self.invalidate_index();
    }

    pub fn invalidate_index(&self) {
        *self.global_index.borrow_mut() = None;
    }

    pub fn root_for(&self, path: &Path) -> Option<&PathBuf> {
        self.roots
            .iter()
            .filter(|r| path.starts_with(r))
            .max_by_key(|r| r.as_os_str().len())
    }

    fn config_for(&self, path: &Path) -> Option<&(PathBuf, TlConfig)> {
        self.configs
            .iter()
            .filter(|(r, _)| path.starts_with(r))
            .max_by_key(|(r, _)| r.as_os_str().len())
    }

    /// Directories searched by `require`, most specific first.
    pub fn search_dirs(&self, from: &Path) -> Vec<PathBuf> {
        let mut dirs = Vec::new();
        let mut push = |d: PathBuf| {
            let d = norm_path(&d);
            if !dirs.contains(&d) {
                dirs.push(d);
            }
        };
        if let Some((root, cfg)) = self.config_for(from) {
            for inc in &cfg.include_dir {
                push(root.join(inc));
            }
            if let Some(src) = &cfg.source_dir {
                push(root.join(src));
            }
            push(root.clone());
        }
        if let Some(root) = self.root_for(from) {
            push(root.clone());
            push(root.join("src"));
            for v in ["5.1", "5.2", "5.3", "5.4"] {
                push(root.join("lua_modules").join("share").join("lua").join(v));
            }
        }
        for r in &self.roots {
            push(r.clone());
        }
        if let Some(parent) = from.parent() {
            push(parent.to_path_buf());
        }
        for d in &self.lua_path_dirs {
            push(d.clone());
        }
        dirs
    }

    /// Lists the module names available for `require` completion.
    pub fn module_names(&self, from: &Path) -> Vec<(String, PathBuf)> {
        let mut out = Vec::new();
        let mut seen = std::collections::HashSet::new();
        let dirs = self.search_dirs(from);
        for dir in dirs.iter().take(dirs.len().min(8)) {
            let mut files = Vec::new();
            collect_tl_files(dir, &mut files, 4);
            for f in files {
                let Ok(rel) = f.strip_prefix(dir) else {
                    continue;
                };
                let s = rel.to_string_lossy().replace('\\', "/");
                let s = s
                    .strip_suffix(".d.tl")
                    .or_else(|| s.strip_suffix(".tl"))
                    .unwrap_or(&s)
                    .to_string();
                let s = s.strip_suffix("/init").unwrap_or(&s).replace('/', ".");
                if s.is_empty() || f == from {
                    continue;
                }
                if seen.insert(s.clone()) {
                    out.push((s, f));
                }
            }
        }
        out
    }

    fn exists(&self, p: &Path) -> bool {
        self.overlays.contains_key(p) || p.is_file()
    }

    fn build_index(&self) -> HashMap<String, PathBuf> {
        let mut files = Vec::new();
        for r in &self.roots {
            collect_tl_files(r, &mut files, 12);
        }
        for p in self.overlays.keys() {
            if !files.contains(p) && p.extension().is_some_and(|e| e == "tl") {
                files.push(p.clone());
            }
        }
        let mut index = HashMap::new();
        for f in files {
            let Some(text) = self.read_file(&f) else {
                continue;
            };
            if !text.contains("global") {
                continue;
            }
            for name in declared_globals(&text) {
                index.entry(name).or_insert_with(|| f.clone());
            }
        }
        index
    }
}

impl Host for Workspace {
    fn read_file(&self, path: &Path) -> Option<Rc<str>> {
        if let Some(t) = self.overlays.get(path) {
            return Some(t.clone());
        }
        if let Some(c) = self.disk_cache.borrow().get(path) {
            return c.clone();
        }
        let text = std::fs::read(path)
            .ok()
            .map(|b| Rc::from(String::from_utf8_lossy(&b).as_ref()));
        self.disk_cache
            .borrow_mut()
            .insert(path.to_path_buf(), text.clone());
        text
    }

    fn resolve_module(&self, name: &str, from: &Path) -> Option<PathBuf> {
        let rel = name.replace('.', "/");
        for dir in self.search_dirs(from) {
            for cand in [
                format!("{rel}.tl"),
                format!("{rel}.d.tl"),
                format!("{rel}/init.tl"),
                format!("{rel}/init.d.tl"),
            ] {
                let p = norm_path(&dir.join(&cand));
                if self.exists(&p) {
                    return Some(p);
                }
            }
        }
        None
    }

    fn find_global(&self, name: &str) -> Option<PathBuf> {
        if self.global_index.borrow().is_none() {
            let idx = self.build_index();
            *self.global_index.borrow_mut() = Some(idx);
        }
        self.global_index
            .borrow()
            .as_ref()
            .and_then(|i| i.get(name).cloned())
    }

    fn global_env_defs(&self) -> Vec<PathBuf> {
        let mut out = Vec::new();
        for (root, cfg) in &self.configs {
            for g in &cfg.global_env_def {
                let probe = root.join("tlconfig.lua");
                if let Some(p) = self.resolve_module(g, &probe) {
                    out.push(p);
                }
            }
        }
        out
    }
}

pub fn collect_tl_files(dir: &Path, out: &mut Vec<PathBuf>, depth: u32) {
    if depth == 0 || out.len() >= MAX_FILES {
        return;
    }
    let Ok(rd) = std::fs::read_dir(dir) else {
        return;
    };
    for e in rd.flatten() {
        let p = e.path();
        let Ok(ft) = e.file_type() else { continue };
        if ft.is_dir() {
            let name = e.file_name();
            let name = name.to_string_lossy();
            if SKIP_DIRS.contains(&name.as_ref()) || name.starts_with('.') {
                continue;
            }
            collect_tl_files(&p, out, depth - 1);
        } else if p.extension().is_some_and(|x| x == "tl") {
            out.push(norm_path(&p));
        }
    }
}

/// Names of globals declared at the top level of a file.
pub fn declared_globals(text: &str) -> Vec<String> {
    let parsed = parse(text);
    let mut out = Vec::new();
    let visit = |stmts: &[crate::syntax::ast::Stmt], out: &mut Vec<String>| {
        for s in stmts {
            match &s.kind {
                StmtKind::Global { names, .. } => {
                    out.extend(names.iter().map(|n| n.name.text.clone()))
                }
                StmtKind::TypeDecl {
                    is_global: true,
                    name,
                    ..
                } => out.push(name.text.clone()),
                StmtKind::Function {
                    path,
                    explicit_global: true,
                    ..
                } if path.len() == 1 => out.push(path[0].text.clone()),
                _ => {}
            }
        }
    };
    visit(&parsed.block.stmts, &mut out);
    for s in &parsed.block.stmts {
        if let StmtKind::Do(b) = &s.kind {
            visit(&b.stmts, &mut out);
        }
    }
    out.retain(|n| !n.is_empty());
    out
}

/// Reads the interesting keys of a `tlconfig.lua` (`return { ... }`).
pub fn parse_tlconfig(text: &str) -> TlConfig {
    let parsed = parse(text);
    let mut cfg = TlConfig::default();
    let Some(items) = parsed.block.stmts.iter().rev().find_map(|s| match &s.kind {
        StmtKind::Return(v) => match v.first().map(|e| &e.kind) {
            Some(ExprKind::Table(items)) => Some(items.clone()),
            _ => None,
        },
        _ => None,
    }) else {
        return cfg;
    };
    let strings = |e: &crate::syntax::ast::Expr| -> Vec<String> {
        match &e.kind {
            ExprKind::Str(s) => vec![s.clone()],
            ExprKind::Table(items) => items
                .iter()
                .filter_map(|i| match i {
                    TableItem::Positional(e) => match &e.kind {
                        ExprKind::Str(s) => Some(s.clone()),
                        _ => None,
                    },
                    _ => None,
                })
                .collect(),
            _ => Vec::new(),
        }
    };
    for item in &items {
        if let TableItem::Named { name, value, .. } = item {
            match name.text.as_str() {
                "source_dir" => cfg.source_dir = strings(value).into_iter().next(),
                "include_dir" => cfg.include_dir = strings(value),
                "global_env_def" => cfg.global_env_def = strings(value),
                _ => {}
            }
        }
    }
    cfg
}

/// Directories derived from `LUA_PATH` templates (`dir/?.lua` → `dir`).
fn lua_path_dirs() -> Vec<PathBuf> {
    let mut out = Vec::new();
    for var in ["LUA_PATH_5_4", "LUA_PATH_5_3", "LUA_PATH", "TL_PATH"] {
        let Ok(v) = std::env::var(var) else { continue };
        for tpl in v.split(';') {
            if let Some(idx) = tpl.find("?") {
                let dir = tpl[..idx].trim_end_matches(['/', '\\']);
                if !dir.is_empty() && dir != "." {
                    let p = norm_path(Path::new(dir));
                    if !out.contains(&p) {
                        out.push(p);
                    }
                }
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_tlconfig() {
        let c = parse_tlconfig(
            r#"return { source_dir = "src", include_dir = { "src", "types" }, global_env_def = "love" }"#,
        );
        assert_eq!(c.source_dir.as_deref(), Some("src"));
        assert_eq!(c.include_dir, vec!["src", "types"]);
        assert_eq!(c.global_env_def, vec!["love"]);
    }

    #[test]
    fn finds_globals() {
        let g = declared_globals(
            "global x: integer = 1\nglobal function f() end\nglobal record R end\nlocal y = 2",
        );
        assert_eq!(g, vec!["x", "f", "R"]);
    }

    #[test]
    fn normalizes() {
        assert_eq!(
            norm_path(Path::new("a/b/../c/./d")),
            PathBuf::from("a").join("c").join("d")
        );
    }
}
