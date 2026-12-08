//! Semantic analysis: name resolution and type checking.
//!
//! An [`Analysis`] checks a set of modules (and, transitively, everything
//! they `require`) in a single shared type store. Besides diagnostics it
//! records everything the IDE layer needs: definitions, references, scopes,
//! member-access sites, call sites and inlay hints.

mod checker;
pub mod types;

use std::collections::HashMap;
use std::path::{Path, PathBuf};
use std::rc::Rc;

use crate::syntax::ast::Block;
use crate::syntax::lexer::Comment;
use crate::syntax::{parse, Span};
pub use types::*;

pub const PRELUDE: &str = include_str!("prelude.d.tl");
pub const STDLIB: &str = include_str!("stdlib.d.tl");

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Severity {
    Error,
    Warning,
    Hint,
}

#[derive(Clone, Debug)]
pub struct Diag {
    pub span: Span,
    pub msg: String,
    pub severity: Severity,
    /// Rendered as faded "unnecessary" code (unused variables).
    pub unnecessary: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DefKind {
    Local,
    Global,
    Param,
    LoopVar,
    LocalFunction,
    GlobalFunction,
    Field,
    Type,
    TypeParam,
}

#[derive(Clone, Debug)]
pub struct Def {
    pub name: Rc<str>,
    pub kind: DefKind,
    pub module: ModId,
    /// Span of the defining name.
    pub span: Span,
    pub ty: Type,
    /// Start of the declaring statement (doc comments are attached here).
    pub decl_start: u32,
    /// Record name for fields.
    pub container: Option<Rc<str>>,
    pub is_const: bool,
    pub used: bool,
    pub written: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RefKind {
    Decl,
    Read,
    Write,
}

#[derive(Clone, Copy, Debug)]
pub struct RefRec {
    pub span: Span,
    pub def: DefId,
    pub kind: RefKind,
}

#[derive(Clone, Debug)]
pub struct ScopeRec {
    pub span: Span,
    /// (name, definition, visible-from offset)
    pub entries: Vec<(Rc<str>, DefId, u32)>,
}

#[derive(Clone, Debug)]
pub struct MemberSite {
    /// Offset of the `.` or `:`.
    pub dot: u32,
    pub ty: Type,
    pub method: bool,
}

#[derive(Clone, Debug)]
pub struct CallSite {
    pub args_span: Span,
    pub args: Vec<Span>,
    pub callee: Type,
    pub method: bool,
}

#[derive(Clone, Debug)]
pub struct RequireSite {
    pub span: Span,
    pub name: String,
    pub path: Option<PathBuf>,
}

pub struct ModuleInfo {
    pub path: PathBuf,
    pub text: Rc<str>,
    pub ast: Rc<Block>,
    pub comments: Rc<Vec<Comment>>,
    pub is_decl: bool,
    pub is_builtin: bool,
    pub done: bool,
    pub diagnostics: Vec<Diag>,
    pub refs: Vec<RefRec>,
    pub scopes: Vec<ScopeRec>,
    pub member_sites: Vec<MemberSite>,
    pub call_sites: Vec<CallSite>,
    pub inlays: Vec<(u32, String)>,
    pub requires: Vec<RequireSite>,
    /// Type of the value returned by the module.
    pub ret: Type,
}

/// Access to files and module resolution, provided by the workspace.
pub trait Host {
    /// Returns file contents (open editor buffers take precedence over disk).
    fn read_file(&self, path: &Path) -> Option<Rc<str>>;
    /// Resolves `require("name")` from the module at `from`.
    fn resolve_module(&self, name: &str, from: &Path) -> Option<PathBuf>;
    /// Finds a workspace file that declares the global `name`.
    fn find_global(&self, name: &str) -> Option<PathBuf>;
    /// Modules whose globals are always loaded (tlconfig `global_env_def`).
    fn global_env_defs(&self) -> Vec<PathBuf> {
        Vec::new()
    }
}

#[derive(Clone, Debug)]
pub struct VarSlot {
    pub def: DefId,
    pub ty: Type,
    pub is_const: bool,
    pub narrowed: bool,
}

pub struct Analysis {
    pub store: TypeStore,
    pub defs: Vec<Def>,
    pub modules: Vec<ModuleInfo>,
    pub by_path: HashMap<PathBuf, ModId>,
    pub globals: HashMap<Rc<str>, VarSlot>,
    pub string_rec: Option<RecId>,
    /// Path used for the built-in standard library definitions.
    pub stdlib_path: PathBuf,
}

impl Analysis {
    /// Creates an analysis with the prelude and standard library loaded.
    pub fn new(host: &dyn Host, stdlib_path: PathBuf) -> Analysis {
        let mut an = Analysis {
            store: TypeStore::default(),
            defs: Vec::new(),
            modules: Vec::new(),
            by_path: HashMap::new(),
            globals: HashMap::new(),
            string_rec: None,
            stdlib_path: stdlib_path.clone(),
        };
        an.check_source(
            host,
            PathBuf::from("<prelude>"),
            Rc::from(PRELUDE),
            true,
            true,
        );
        an.check_source(host, stdlib_path, Rc::from(STDLIB), true, true);
        if let Some(VarSlot {
            ty: Type::TypeDecl(t),
            ..
        }) = an.globals.get("string")
        {
            if let Type::Record(r, _) = **t {
                an.string_rec = Some(r);
            }
        }
        for p in host.global_env_defs() {
            an.load(host, &p);
        }
        an
    }

    /// Loads and checks a module by path (memoized).
    pub fn load(&mut self, host: &dyn Host, path: &Path) -> Option<ModId> {
        if let Some(&id) = self.by_path.get(path) {
            return Some(id);
        }
        let text = host.read_file(path)?;
        let is_decl = path.to_string_lossy().ends_with(".d.tl");
        Some(self.check_source(host, path.to_path_buf(), text, is_decl, false))
    }

    fn check_source(
        &mut self,
        host: &dyn Host,
        path: PathBuf,
        text: Rc<str>,
        is_decl: bool,
        builtin: bool,
    ) -> ModId {
        let parsed = parse(&text);
        let id = self.modules.len() as ModId;
        let ast = Rc::new(parsed.block);
        let mut diagnostics = Vec::new();
        if !builtin {
            for (span, msg) in &parsed.errors {
                diagnostics.push(Diag {
                    span: *span,
                    msg: msg.clone(),
                    severity: Severity::Error,
                    unnecessary: false,
                });
            }
        }
        let arity = !parsed.comments.iter().any(|c| {
            let t = c.text.trim_start_matches('-').trim();
            t.starts_with("#pragma") && t.contains("arity") && t.contains("off")
        });
        self.modules.push(ModuleInfo {
            path: path.clone(),
            text: text.clone(),
            ast: ast.clone(),
            comments: Rc::new(parsed.comments),
            is_decl,
            is_builtin: builtin,
            done: false,
            diagnostics,
            refs: Vec::new(),
            scopes: Vec::new(),
            member_sites: Vec::new(),
            call_sites: Vec::new(),
            inlays: Vec::new(),
            requires: Vec::new(),
            ret: Type::Unknown,
        });
        self.by_path.insert(path, id);
        checker::check_module(self, host, id, &ast, arity);
        self.modules[id as usize].done = true;
        id
    }

    pub fn module(&self, path: &Path) -> Option<&ModuleInfo> {
        self.by_path.get(path).map(|&id| &self.modules[id as usize])
    }

    pub fn module_id(&self, path: &Path) -> Option<ModId> {
        self.by_path.get(path).copied()
    }

    pub fn show(&self, t: &Type) -> String {
        self.store.show(t)
    }
}
