//! IDE features computed from an [`Analysis`]. Independent of the LSP wire
//! format: results are expressed with module ids and byte spans.

pub mod line_index;

use std::collections::HashMap;
use std::path::PathBuf;
use std::rc::Rc;

use crate::check::{Analysis, CallSite, Def, DefId, DefKind, FnType, ModId, RefKind, Type};
use crate::syntax::ast::{RecordEntry, Stmt, StmtKind, TypeDef};
use crate::syntax::Span;

// ------------------------------------------------------------------ lookup

/// The definition referenced (or declared) at `offset`, with the span of the reference.
pub fn def_at(an: &Analysis, m: ModId, offset: u32) -> Option<(DefId, Span)> {
    let info = &an.modules[m as usize];
    info.refs
        .iter()
        .filter(|r| r.span.start <= offset && offset <= r.span.end)
        .min_by_key(|r| (r.span.len(), std::cmp::Reverse(r.span.start)))
        .map(|r| (r.def, r.span))
}

pub fn require_at(an: &Analysis, m: ModId, offset: u32) -> Option<(Span, String, Option<PathBuf>)> {
    an.modules[m as usize]
        .requires
        .iter()
        .find(|r| r.span.start <= offset && offset <= r.span.end)
        .map(|r| (r.span, r.name.clone(), r.path.clone()))
}

pub fn def_location(an: &Analysis, def: DefId) -> Option<(PathBuf, Span)> {
    let d = &an.defs[def as usize];
    let m = &an.modules[d.module as usize];
    if m.path.to_string_lossy().starts_with('<') {
        return None;
    }
    Some((m.path.clone(), d.span))
}

/// All references to a definition across the analysis.
pub fn references(an: &Analysis, def: DefId, include_decl: bool) -> Vec<(ModId, Span, RefKind)> {
    let mut out = Vec::new();
    for (mi, m) in an.modules.iter().enumerate() {
        for r in &m.refs {
            if r.def == def && (include_decl || r.kind != RefKind::Decl) {
                out.push((mi as ModId, r.span, r.kind));
            }
        }
    }
    let d = &an.defs[def as usize];
    if include_decl
        && !out.iter().any(|(m, s, _)| *m == d.module && *s == d.span)
        && !d.span.is_empty()
    {
        out.push((d.module, d.span, RefKind::Decl));
    }
    out.sort_by_key(|(m, s, _)| (*m, s.start));
    out.dedup_by_key(|(m, s, _)| (*m, s.start));
    out
}

/// The definition of the type of a definition (for "go to type definition").
pub fn type_def(an: &Analysis, def: DefId) -> Option<DefId> {
    fn of(an: &Analysis, t: &Type) -> Option<DefId> {
        match t {
            Type::Record(r, _) => an.store.records[*r as usize].def,
            Type::Enum(e) => an.store.enums[*e as usize].def,
            Type::TypeDecl(t) => of(an, t),
            Type::Array(e) => of(an, e),
            Type::Map(_, v) => of(an, v),
            Type::Union(ts) => ts.iter().find_map(|t| of(an, t)),
            _ => None,
        }
    }
    of(an, &an.defs[def as usize].ty)
}

// ------------------------------------------------------------------ hover

pub fn hover(an: &Analysis, m: ModId, offset: u32) -> Option<(Span, String)> {
    if let Some((span, name, path)) = require_at(an, m, offset) {
        let body = match path {
            Some(p) => format!("```teal\nmodule \"{name}\"\n```\n`{}`", p.display()),
            None => format!("```teal\nmodule \"{name}\"\n```\nmodule not found"),
        };
        return Some((span, body));
    }
    let (def, span) = def_at(an, m, offset)?;
    Some((span, describe(an, def)))
}

/// Markdown description of a definition: signature plus doc comment.
pub fn describe(an: &Analysis, def: DefId) -> String {
    let mut out = format!("```teal\n{}\n```", signature(an, def));
    if let Some(doc) = doc_comment(an, def) {
        out.push_str("\n---\n");
        out.push_str(&doc);
    }
    out
}

pub fn signature(an: &Analysis, def: DefId) -> String {
    let d = &an.defs[def as usize];
    let ty = &d.ty;
    let show = |t: &Type| an.store.show(t);
    match d.kind {
        DefKind::Type | DefKind::Global if matches!(ty, Type::TypeDecl(_)) => {
            let Type::TypeDecl(inner) = ty else {
                unreachable!()
            };
            let prefix = if d.kind == DefKind::Global {
                "global "
            } else if d.container.is_some() {
                ""
            } else {
                "local "
            };
            describe_type_decl(an, prefix, &d.name, inner)
        }
        DefKind::Field => {
            let container = d.container.as_deref().unwrap_or("?");
            match ty {
                Type::Function(f) => {
                    let sep = if f.is_method { ":" } else { "." };
                    format!(
                        "function {container}{sep}{}{}",
                        d.name,
                        fn_tail(an, f, f.is_method)
                    )
                }
                Type::TypeDecl(inner) => {
                    describe_type_decl(an, "", &format!("{container}.{}", d.name), inner)
                }
                _ => format!("(field) {container}.{}: {}", d.name, show(ty)),
            }
        }
        DefKind::LocalFunction | DefKind::GlobalFunction | DefKind::Local | DefKind::Global
            if matches!(ty, Type::Function(_)) =>
        {
            let Type::Function(f) = ty else {
                unreachable!()
            };
            let prefix = match d.kind {
                DefKind::LocalFunction | DefKind::Local => "local function",
                DefKind::GlobalFunction => "function",
                _ => "global function",
            };
            format!("{prefix} {}{}", d.name, fn_tail(an, f, false))
        }
        DefKind::Local | DefKind::LoopVar => {
            let c = if d.is_const { " <const>" } else { "" };
            format!("local {}{c}: {}", d.name, show(ty))
        }
        DefKind::Global => format!("global {}: {}", d.name, show(ty)),
        DefKind::Param => format!("(parameter) {}: {}", d.name, show(ty)),
        DefKind::TypeParam => format!("(type parameter) {}", d.name),
        DefKind::LocalFunction | DefKind::GlobalFunction | DefKind::Type => {
            format!("{}: {}", d.name, show(ty))
        }
    }
}

/// `<T>(a: integer, b?: string): string`
pub fn fn_tail(an: &Analysis, f: &FnType, skip_self: bool) -> String {
    let mut out = String::new();
    an.store.show_type_params(&f.type_params, &mut out);
    out.push('(');
    let mut g = (*f).clone();
    if skip_self && !g.params.is_empty() {
        g.params.remove(0);
    }
    an.store.show_params(&g, &mut out, 0, true);
    out.push(')');
    an.store.show_rets(f, &mut out, 0);
    out
}

fn describe_type_decl(an: &Analysis, prefix: &str, name: &str, t: &Type) -> String {
    match t {
        Type::Record(r, _) => {
            let info = &an.store.records[*r as usize];
            if info.def.is_some_and(|d| {
                an.defs[d as usize].name.as_ref() != name.rsplit('.').next().unwrap_or(name)
            }) {
                return format!("{prefix}type {name} = {}", an.store.show(t));
            }
            let kw = if info.is_interface {
                "interface"
            } else {
                "record"
            };
            let mut out = format!("{prefix}{kw} {name}");
            an.store.show_type_params(&info.type_params, &mut out);
            let mut header = Vec::new();
            if let Some(e) = &info.array_elem {
                header.push(format!("{{{}}}", an.store.show(e)));
            }
            for i in &info.interfaces {
                header.push(an.store.show(i));
            }
            if info.is_userdata {
                header.push("userdata".into());
            }
            if !header.is_empty() {
                out.push_str(" is ");
                out.push_str(&header.join(", "));
            }
            out.push('\n');
            let mut shown = 0;
            for f in &info.fields {
                if shown >= 40 {
                    out.push_str("   ...\n");
                    break;
                }
                shown += 1;
                match &f.ty {
                    Type::TypeDecl(inner) => {
                        let kind = match &**inner {
                            Type::Record(r, _) if an.store.records[*r as usize].is_interface => {
                                "interface"
                            }
                            Type::Record(..) => "record",
                            Type::Enum(_) => "enum",
                            _ => "type",
                        };
                        out.push_str(&format!("   {kind} {}\n", f.name));
                    }
                    other => out.push_str(&format!("   {}: {}\n", f.name, an.store.show(other))),
                }
            }
            let mut metas: Vec<_> = info.meta.iter().collect();
            metas.sort_by(|a, b| a.0.cmp(b.0));
            for (k, v) in metas {
                out.push_str(&format!("   metamethod {k}: {}\n", an.store.show(v)));
            }
            out.push_str("end");
            out
        }
        Type::Enum(e) => {
            let info = &an.store.enums[*e as usize];
            if an
                .defs
                .get(info.def.unwrap_or(u32::MAX) as usize)
                .is_some_and(|d| d.name.as_ref() != name.rsplit('.').next().unwrap_or(name))
            {
                return format!("{prefix}type {name} = {}", info.name);
            }
            let mut out = format!("{prefix}enum {name}\n");
            for m in info.members.iter().take(60) {
                out.push_str(&format!("   \"{m}\"\n"));
            }
            out.push_str("end");
            out
        }
        Type::GenericAlias(a) => {
            let info = &an.store.aliases[*a as usize];
            let mut out = format!("{prefix}type {name}");
            an.store.show_type_params(&info.params, &mut out);
            out.push_str(&format!(" = {}", an.store.show(&info.body)));
            out
        }
        other => format!("{prefix}type {name} = {}", an.store.show(other)),
    }
}

/// Comments directly above the declaration (or trailing on the same line for fields).
pub fn doc_comment(an: &Analysis, def: DefId) -> Option<String> {
    let d = &an.defs[def as usize];
    let m = &an.modules[d.module as usize];
    let text = &m.text;
    let anchor = d.decl_start as usize;
    let comments = &m.comments;
    // index of the last comment ending before the anchor
    let idx = comments.partition_point(|c| (c.span.end as usize) <= anchor);
    let mut lines: Vec<String> = Vec::new();
    let mut cur = anchor;
    let mut i = idx;
    while i > 0 {
        let c = &comments[i - 1];
        let between = &text[c.span.end as usize..cur];
        if !between.chars().all(char::is_whitespace) || between.matches('\n').count() > 1 {
            break;
        }
        // the comment must start its own line
        let line_start = text[..c.span.start as usize]
            .rfind('\n')
            .map(|p| p + 1)
            .unwrap_or(0);
        if !text[line_start..c.span.start as usize].trim().is_empty() {
            break;
        }
        lines.push(clean_comment(&c.text));
        cur = c.span.start as usize;
        i -= 1;
    }
    lines.reverse();
    let doc = lines.join("\n").trim().to_string();
    if doc.is_empty() || doc.starts_with("#pragma") {
        None
    } else {
        Some(doc)
    }
}

fn clean_comment(c: &str) -> String {
    let body = c.strip_prefix("--").unwrap_or(c);
    if body.starts_with('[') {
        let level = body[1..].chars().take_while(|&ch| ch == '=').count();
        let open = level + 2;
        if body.len() >= open * 2 {
            return body[open..body.len() - open].trim().to_string();
        }
    }
    let body = body.strip_prefix('-').unwrap_or(body);
    body.strip_prefix(' ')
        .unwrap_or(body)
        .trim_end()
        .to_string()
}

// ------------------------------------------------------------------ completion

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ItemKind {
    Variable,
    Function,
    Method,
    Field,
    Record,
    Interface,
    Enum,
    TypeAlias,
    Keyword,
    Module,
    EnumMember,
}

#[derive(Clone, Debug)]
pub struct Item {
    pub label: String,
    pub kind: ItemKind,
    pub detail: Option<String>,
    pub def: Option<DefId>,
    /// Lower sorts first.
    pub rank: u8,
    pub insert: Option<String>,
}

const KEYWORDS: &[&str] = &[
    "and",
    "break",
    "do",
    "else",
    "elseif",
    "end",
    "false",
    "for",
    "function",
    "goto",
    "if",
    "in",
    "local",
    "nil",
    "not",
    "or",
    "repeat",
    "return",
    "then",
    "true",
    "until",
    "while",
    "global",
    "record",
    "enum",
    "interface",
    "type",
    "as",
    "is",
    "where",
];

const BUILTIN_TYPES: &[&str] = &[
    "any", "boolean", "integer", "number", "string", "thread", "userdata", "nil",
];

fn is_ident(c: u8) -> bool {
    c.is_ascii_alphanumeric() || c == b'_' || c >= 0x80
}

/// Start offset of the identifier ending at `offset`.
pub fn word_start(text: &str, offset: u32) -> u32 {
    let b = text.as_bytes();
    let mut i = (offset as usize).min(b.len());
    while i > 0 && is_ident(b[i - 1]) {
        i -= 1;
    }
    i as u32
}

pub enum CompletionContext {
    /// Inside `require("...`: the partial module name typed so far.
    Require(String),
    Member {
        dot: u32,
        method: bool,
    },
    Scope,
}

pub fn completion_context(text: &str, offset: u32) -> CompletionContext {
    let b = text.as_bytes();
    let off = (offset as usize).min(b.len());
    // inside a string passed to require?
    let line_start = text[..off].rfind('\n').map(|p| p + 1).unwrap_or(0);
    let line = &text[line_start..off];
    if let Some(q) = line.rfind(['"', '\'']) {
        let quote = line.as_bytes()[q];
        let before = line[..q].trim_end();
        let in_string = line[q + 1..].bytes().all(|c| c != quote);
        let before = before
            .strip_suffix('(')
            .map(str::trim_end)
            .unwrap_or(before);
        if in_string && before.ends_with("require") {
            return CompletionContext::Require(line[q + 1..].to_string());
        }
    }
    let ws = word_start(text, offset) as usize;
    if ws > 0 {
        let c = b[ws - 1];
        if c == b'.' && !(ws >= 2 && b[ws - 2] == b'.') {
            return CompletionContext::Member {
                dot: ws as u32 - 1,
                method: false,
            };
        }
        if c == b':' && !(ws >= 2 && b[ws - 2] == b':') {
            return CompletionContext::Member {
                dot: ws as u32 - 1,
                method: true,
            };
        }
    }
    CompletionContext::Scope
}

fn item_kind(an: &Analysis, d: &Def) -> ItemKind {
    match &d.ty {
        Type::TypeDecl(t) => match &**t {
            Type::Record(r, _) if an.store.records[*r as usize].is_interface => ItemKind::Interface,
            Type::Record(..) => ItemKind::Record,
            Type::Enum(_) => ItemKind::Enum,
            _ => ItemKind::TypeAlias,
        },
        Type::Function(f) if d.kind == DefKind::Field && f.is_method => ItemKind::Method,
        Type::Function(_) | Type::Poly(_) => ItemKind::Function,
        _ if d.kind == DefKind::Field => ItemKind::Field,
        _ => ItemKind::Variable,
    }
}

fn type_item_kind(an: &Analysis, t: &Type, method: bool) -> ItemKind {
    match t {
        Type::Function(f) if f.is_method || method => ItemKind::Method,
        Type::Function(_) | Type::Poly(_) => ItemKind::Function,
        Type::TypeDecl(inner) => match &**inner {
            Type::Record(r, _) if an.store.records[*r as usize].is_interface => ItemKind::Interface,
            Type::Record(..) => ItemKind::Record,
            Type::Enum(_) => ItemKind::Enum,
            _ => ItemKind::TypeAlias,
        },
        _ => ItemKind::Field,
    }
}

pub fn member_items(an: &Analysis, ty: &Type, method: bool) -> Vec<Item> {
    let mut out = Vec::new();
    let add_record = |r: u32, args: &[Type], out: &mut Vec<Item>| {
        for (name, t, def) in an.store.all_fields(r, args) {
            if method && !matches!(t, Type::Function(_) | Type::Poly(_)) {
                continue;
            }
            let detail = match &t {
                Type::Function(f) => Some(format!("function{}", fn_tail(an, f, method))),
                Type::TypeDecl(_) => Some(an.store.show(&t)),
                other => Some(an.store.show(other)),
            };
            out.push(Item {
                label: name.to_string(),
                kind: type_item_kind(an, &t, method),
                detail,
                def,
                rank: 0,
                insert: None,
            });
        }
    };
    match ty {
        Type::Record(r, args) => add_record(*r, args, &mut out),
        Type::TypeDecl(inner) => {
            if let Type::Record(r, args) = &**inner {
                add_record(*r, args, &mut out);
            }
        }
        Type::String | Type::StrLit(_) | Type::Enum(_) => {
            if let Some(r) = an.string_rec {
                add_record(r, &[], &mut out);
            }
        }
        Type::TableLit(lit) => {
            for (n, t) in &lit.fields {
                out.push(Item {
                    label: n.to_string(),
                    kind: ItemKind::Field,
                    detail: Some(an.store.show(t)),
                    def: None,
                    rank: 0,
                    insert: None,
                });
            }
        }
        Type::Union(ts) => {
            let mut seen = std::collections::HashSet::new();
            for t in ts.iter() {
                for it in member_items(an, t, method) {
                    if seen.insert(it.label.clone()) {
                        out.push(it);
                    }
                }
            }
        }
        _ => {}
    }
    out
}

pub fn completion(
    an: &Analysis,
    m: ModId,
    offset: u32,
    modules: &dyn Fn() -> Vec<String>,
) -> Vec<Item> {
    let info = &an.modules[m as usize];
    match completion_context(&info.text, offset) {
        CompletionContext::Require(_) => modules()
            .into_iter()
            .map(|name| Item {
                label: name,
                kind: ItemKind::Module,
                detail: None,
                def: None,
                rank: 0,
                insert: None,
            })
            .collect(),
        CompletionContext::Member { dot, method } => {
            let site = info.member_sites.iter().rev().find(|s| s.dot == dot);
            match site {
                Some(s) => member_items(an, &s.ty, method),
                None => Vec::new(),
            }
        }
        CompletionContext::Scope => scope_items(an, m, offset),
    }
}

pub fn scope_items(an: &Analysis, m: ModId, offset: u32) -> Vec<Item> {
    let info = &an.modules[m as usize];
    let mut visible: HashMap<Rc<str>, (DefId, u32)> = HashMap::new();
    let mut scopes: Vec<_> = info
        .scopes
        .iter()
        .filter(|s| s.span.contains(offset))
        .collect();
    // outermost first so inner declarations win
    scopes.sort_by_key(|s| std::cmp::Reverse(s.span.len()));
    for s in scopes {
        for (name, def, from) in &s.entries {
            if *from <= offset {
                visible.insert(name.clone(), (*def, s.span.len()));
            }
        }
    }
    let mut out = Vec::new();
    for (name, (def, _)) in &visible {
        let d = &an.defs[*def as usize];
        // don't offer the identifier being typed as its own completion
        if d.module == m && d.span.contains(offset) {
            continue;
        }
        out.push(Item {
            label: name.to_string(),
            kind: item_kind(an, d),
            detail: Some(short_detail(an, d)),
            def: Some(*def),
            rank: 0,
            insert: None,
        });
    }
    for (name, slot) in &an.globals {
        if visible.contains_key(name) {
            continue;
        }
        let d = &an.defs[slot.def as usize];
        let builtin = an.modules[d.module as usize].is_builtin;
        out.push(Item {
            label: name.to_string(),
            kind: item_kind(an, d),
            detail: Some(short_detail(an, d)),
            def: Some(slot.def),
            rank: if builtin { 2 } else { 1 },
            insert: None,
        });
    }
    for kw in KEYWORDS {
        out.push(Item {
            label: kw.to_string(),
            kind: ItemKind::Keyword,
            detail: None,
            def: None,
            rank: 3,
            insert: None,
        });
    }
    for t in BUILTIN_TYPES {
        if !visible.contains_key(*t) {
            out.push(Item {
                label: t.to_string(),
                kind: ItemKind::TypeAlias,
                detail: Some("builtin type".into()),
                def: None,
                rank: 3,
                insert: None,
            });
        }
    }
    out
}

fn short_detail(an: &Analysis, d: &Def) -> String {
    match &d.ty {
        Type::Function(f) => format!("function{}", fn_tail(an, f, false)),
        t => an.store.show(t),
    }
}

// ------------------------------------------------------------------ signature help

pub struct Signature {
    pub label: String,
    /// Byte ranges of the parameters within `label`.
    pub params: Vec<(usize, usize)>,
    pub doc: Option<String>,
}

pub struct SignatureHelp {
    pub signatures: Vec<Signature>,
    pub active_signature: usize,
    pub active_param: usize,
}

pub fn signature_help(an: &Analysis, m: ModId, offset: u32) -> Option<SignatureHelp> {
    let info = &an.modules[m as usize];
    let text = &info.text;
    let site: &CallSite = info
        .call_sites
        .iter()
        .filter(|c| {
            let s = c.args_span;
            if text.as_bytes().get(s.start as usize) != Some(&b'(') || offset <= s.start {
                return false;
            }
            let closed = s.end > s.start && text.as_bytes().get(s.end as usize - 1) == Some(&b')');
            if closed {
                offset < s.end
            } else {
                offset <= s.end || text[s.end as usize..offset as usize].trim().is_empty()
            }
        })
        .min_by_key(|c| c.args_span.len())?;
    let active_param = site.args.iter().filter(|a| a.end < offset).count();
    let fns: Vec<Rc<FnType>> = match &site.callee {
        Type::Function(f) => vec![f.clone()],
        Type::Poly(ps) => ps
            .iter()
            .filter_map(|t| match t {
                Type::Function(f) => Some(f.clone()),
                _ => None,
            })
            .collect(),
        _ => return None,
    };
    if fns.is_empty() {
        return None;
    }
    let mut sigs = Vec::new();
    let mut active_signature = 0;
    for (i, f) in fns.iter().enumerate() {
        let skip = usize::from(site.method && !f.params.is_empty());
        let mut label = String::from("function");
        an.store.show_type_params(&f.type_params, &mut label);
        label.push('(');
        let mut ranges = Vec::new();
        for (j, p) in f.params.iter().enumerate().skip(skip) {
            if j > skip {
                label.push_str(", ");
            }
            let start = label.len();
            if let Some(n) = &p.name {
                label.push_str(n);
                if p.opt {
                    label.push('?');
                }
                label.push_str(": ");
            } else if p.opt {
                label.push_str("? ");
            }
            label.push_str(&an.store.show(&p.ty));
            ranges.push((start, label.len()));
        }
        if let Some(va) = &f.varargs {
            if f.params.len() > skip {
                label.push_str(", ");
            }
            let start = label.len();
            label.push_str("...: ");
            label.push_str(&an.store.show(va));
            ranges.push((start, label.len()));
        }
        label.push(')');
        an.store.show_rets(f, &mut label, 0);
        let nparams = f.params.len() - skip;
        if active_signature == 0 && (active_param < nparams || f.varargs.is_some()) && i > 0 {
            active_signature = i;
        }
        sigs.push(Signature {
            label,
            params: ranges,
            doc: None,
        });
    }
    // prefer the first overload that can take the active parameter
    for (i, f) in fns.iter().enumerate() {
        let skip = usize::from(site.method && !f.params.is_empty());
        if active_param < f.params.len() - skip || f.varargs.is_some() {
            active_signature = i;
            break;
        }
    }
    let nparams = sigs[active_signature].params.len();
    let has_va = fns[active_signature].varargs.is_some();
    let ap = if has_va && nparams > 0 {
        active_param.min(nparams - 1)
    } else {
        active_param
    };
    Some(SignatureHelp {
        signatures: sigs,
        active_signature,
        active_param: ap,
    })
}

// ------------------------------------------------------------------ symbols

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SymKind {
    Function,
    Method,
    Variable,
    Constant,
    Record,
    Interface,
    Enum,
    TypeAlias,
    Field,
    EnumMember,
}

#[derive(Clone, Debug)]
pub struct Symbol {
    pub name: String,
    pub detail: Option<String>,
    pub kind: SymKind,
    pub range: Span,
    pub selection: Span,
    pub children: Vec<Symbol>,
}

pub fn document_symbols(stmts: &[Stmt]) -> Vec<Symbol> {
    let mut out = Vec::new();
    for s in stmts {
        symbols_of_stmt(s, &mut out, true);
    }
    out
}

fn symbols_of_stmt(s: &Stmt, out: &mut Vec<Symbol>, top: bool) {
    match &s.kind {
        StmtKind::Local { names, .. } | StmtKind::Global { names, .. } => {
            if !top {
                return;
            }
            for n in names {
                if n.name.is_missing() {
                    continue;
                }
                let is_const = n.attrib.as_ref().is_some_and(|a| a.text == "const");
                out.push(Symbol {
                    name: n.name.text.clone(),
                    detail: None,
                    kind: if is_const {
                        SymKind::Constant
                    } else {
                        SymKind::Variable
                    },
                    range: s.span,
                    selection: n.name.span,
                    children: Vec::new(),
                });
            }
        }
        StmtKind::LocalFunction { name, func } | StmtKind::Macroexp { name, func } => {
            let mut children = Vec::new();
            for st in &func.body.stmts {
                symbols_of_stmt(st, &mut children, false);
            }
            out.push(Symbol {
                name: name.text.clone(),
                detail: None,
                kind: SymKind::Function,
                range: s.span,
                selection: name.span,
                children,
            });
        }
        StmtKind::Function {
            path, method, func, ..
        } => {
            if path.iter().any(|n| n.is_missing()) {
                return;
            }
            let names: Vec<&str> = path.iter().map(|n| n.text.as_str()).collect();
            let name = if *method && names.len() > 1 {
                format!(
                    "{}:{}",
                    names[..names.len() - 1].join("."),
                    names[names.len() - 1]
                )
            } else {
                names.join(".")
            };
            let mut children = Vec::new();
            for st in &func.body.stmts {
                symbols_of_stmt(st, &mut children, false);
            }
            out.push(Symbol {
                name,
                detail: None,
                kind: if *method {
                    SymKind::Method
                } else {
                    SymKind::Function
                },
                range: s.span,
                selection: path.last().unwrap().span,
                children,
            });
        }
        StmtKind::TypeDecl { name, def, .. } => {
            if name.is_missing() {
                return;
            }
            out.push(type_symbol(&name.text, name.span, s.span, def));
        }
        StmtKind::Do(b) if top => {
            for st in &b.stmts {
                symbols_of_stmt(st, out, true);
            }
        }
        _ => {}
    }
}

fn type_symbol(name: &str, sel: Span, range: Span, def: &TypeDef) -> Symbol {
    match def {
        TypeDef::Record(body) => {
            let mut children = Vec::new();
            for e in &body.entries {
                match e {
                    RecordEntry::Field {
                        name,
                        is_meta,
                        start,
                        ..
                    } => {
                        if name.is_missing() {
                            continue;
                        }
                        children.push(Symbol {
                            name: name.text.clone(),
                            detail: is_meta.then(|| "metamethod".to_string()),
                            kind: SymKind::Field,
                            range: Span {
                                start: *start,
                                end: name.span.end.max(*start),
                            },
                            selection: name.span,
                            children: Vec::new(),
                        });
                    }
                    RecordEntry::Nested {
                        name, def, start, ..
                    } => {
                        if name.is_missing() {
                            continue;
                        }
                        children.push(type_symbol(
                            &name.text,
                            name.span,
                            Span {
                                start: *start,
                                end: name.span.end,
                            },
                            def,
                        ));
                    }
                }
            }
            Symbol {
                name: name.to_string(),
                detail: None,
                kind: if body.is_interface {
                    SymKind::Interface
                } else {
                    SymKind::Record
                },
                range,
                selection: sel,
                children,
            }
        }
        TypeDef::Enum(members) => Symbol {
            name: name.to_string(),
            detail: None,
            kind: SymKind::Enum,
            range,
            selection: sel,
            children: members
                .iter()
                .map(|(m, sp)| Symbol {
                    name: m.clone(),
                    detail: None,
                    kind: SymKind::EnumMember,
                    range: *sp,
                    selection: *sp,
                    children: Vec::new(),
                })
                .collect(),
        },
        TypeDef::Alias(_) | TypeDef::Require(_) => Symbol {
            name: name.to_string(),
            detail: None,
            kind: SymKind::TypeAlias,
            range,
            selection: sel,
            children: Vec::new(),
        },
    }
}

/// Definitions suitable for workspace symbol search.
pub fn workspace_symbols(an: &Analysis, query: &str) -> Vec<DefId> {
    let q = query.to_lowercase();
    let mut out = Vec::new();
    for (i, d) in an.defs.iter().enumerate() {
        if an.modules[d.module as usize].is_builtin || d.span.is_empty() {
            continue;
        }
        let interesting = match d.kind {
            DefKind::Type | DefKind::GlobalFunction | DefKind::Global | DefKind::LocalFunction => {
                true
            }
            DefKind::Field => matches!(d.ty, Type::Function(_)),
            _ => false,
        };
        if interesting && fuzzy(&d.name.to_lowercase(), &q) {
            out.push(i as DefId);
        }
        if out.len() >= 500 {
            break;
        }
    }
    out
}

fn fuzzy(name: &str, q: &str) -> bool {
    let mut it = name.chars();
    q.chars().all(|c| it.any(|n| n == c))
}

/// Whether `name` is a valid Teal identifier (for rename).
pub fn is_valid_identifier(name: &str) -> bool {
    let mut chars = name.chars();
    matches!(chars.next(), Some(c) if c.is_alphabetic() || c == '_')
        && chars.all(|c| c.is_alphanumeric() || c == '_')
        && !crate::syntax::lexer::is_keyword(name)
}
