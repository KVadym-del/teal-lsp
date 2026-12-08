//! The type checker. Conservative by design: whenever inference is uncertain
//! it produces `Type::Unknown`, which is compatible with everything, so that
//! reported diagnostics are reliable.

use std::collections::{HashMap, HashSet};
use std::path::PathBuf;
use std::rc::Rc;

use super::types::Param;
use super::types::*;
use super::*;
use crate::syntax::ast::*;
use crate::syntax::Span;

#[derive(Default)]
struct Out {
    diags: Vec<Diag>,
    refs: Vec<RefRec>,
    scopes: Vec<ScopeRec>,
    member_sites: Vec<MemberSite>,
    call_sites: Vec<CallSite>,
    inlays: Vec<(u32, String)>,
    requires: Vec<RequireSite>,
    ret: Option<Type>,
}

struct Scope {
    vars: HashMap<Rc<str>, VarSlot>,
    rec: Option<usize>,
    declared: Vec<DefId>,
    warn_unused: bool,
}

struct FnCtx {
    /// Declared return types; `None` at module level (anything goes).
    rets: Option<(Vec<Type>, bool)>,
    varargs: Option<Type>,
}

#[derive(Clone, Debug)]
struct Multi {
    types: Vec<Type>,
    /// The last type repeats an unknown number of times.
    va: bool,
}

impl Multi {
    fn one(t: Type) -> Multi {
        Multi {
            types: vec![t],
            va: false,
        }
    }
    fn unknown() -> Multi {
        Multi {
            types: vec![Type::Unknown],
            va: true,
        }
    }
    fn first(&self) -> Type {
        match self.types.first() {
            Some(t) => t.clone(),
            None if self.va => Type::Unknown,
            None => Type::Nil,
        }
    }
    fn get(&self, i: usize) -> Option<Type> {
        if i < self.types.len() {
            Some(self.types[i].clone())
        } else if self.va {
            Some(self.types.last().cloned().unwrap_or(Type::Unknown))
        } else {
            None
        }
    }
}

enum Lookup {
    Found(Type, Option<DefId>),
    /// The key definitely does not exist; the flag tells whether the type is record-like.
    Missing(bool),
    Lenient,
}

type Facts = Vec<(Rc<str>, Type)>;

struct PendingAlias {
    name: String,
    tps: Vec<TypeParamExpr>,
    def: TypeDef,
    global: bool,
}

/// A hoisted type declaration whose resolution waits for its statement,
/// because it depends on a local declared earlier in the same block.
#[derive(Clone)]
enum Deferred {
    Alias(DefId),
    /// The record and the ids of all records created for it (nested ones too).
    Record(RecId, std::ops::Range<RecId>),
}

pub(super) fn check_module(
    an: &mut Analysis,
    host: &dyn Host,
    id: ModId,
    ast: &Block,
    arity: bool,
) {
    let m = &an.modules[id as usize];
    let src = m.text.clone();
    let path = m.path.clone();
    let is_decl = m.is_decl;
    let quiet = m.is_builtin;
    let mut c = Checker {
        an,
        host,
        m: id,
        src: src.clone(),
        path,
        is_decl,
        quiet,
        arity,
        scopes: Vec::new(),
        fns: Vec::new(),
        self_types: Vec::new(),
        out: Out::default(),
        is_types: HashMap::new(),
        hoisted: HashSet::new(),
        presigs: HashMap::new(),
        pending_aliases: HashMap::new(),
        deferred: HashMap::new(),
        deferred_rids: HashSet::new(),
        prescan_after: None,
    };
    c.push_scope(Some(Span::new(0, src.len())), true);
    c.fns.push(FnCtx {
        rets: None,
        varargs: Some(Type::Unknown),
    });
    c.block_stmts(&ast.stmts);
    c.fns.pop();
    c.pop_scope();

    let out = std::mem::take(&mut c.out);
    let info = &mut c.an.modules[id as usize];
    info.diagnostics.extend(out.diags);
    info.refs = out.refs;
    info.scopes = out.scopes;
    info.member_sites = out.member_sites;
    info.call_sites = out.call_sites;
    info.inlays = out.inlays;
    info.requires = out.requires;
    info.ret = out.ret.unwrap_or(Type::Unknown);
}

struct Checker<'a> {
    an: &'a mut Analysis,
    host: &'a dyn Host,
    m: ModId,
    src: Rc<str>,
    path: PathBuf,
    is_decl: bool,
    quiet: bool,
    arity: bool,
    scopes: Vec<Scope>,
    fns: Vec<FnCtx>,
    self_types: Vec<Type>,
    out: Out,
    /// Resolved types of `x is T` expressions, keyed by expression start.
    is_types: HashMap<u32, Type>,
    /// Type declarations already processed by hoisting (statement starts).
    hoisted: HashSet<u32>,
    /// Pre-computed signatures of `function R.f()` statements.
    presigs: HashMap<u32, (Rc<FnType>, Option<DefId>)>,
    /// Hoisted type aliases not resolved yet (resolved on first use).
    pending_aliases: HashMap<DefId, PendingAlias>,
    /// Type declarations resolved at their statement, keyed by statement start.
    deferred: HashMap<u32, Deferred>,
    /// Records (and their nested records) whose body is not filled yet.
    deferred_rids: HashSet<RecId>,
    /// Record ids whose `function R.f()` statements still need pre-scanning
    /// once the current statement is done.
    prescan_after: Option<std::ops::Range<RecId>>,
}

impl<'a> Checker<'a> {
    // =================================================================== utils

    fn err(&mut self, span: Span, msg: impl Into<String>) {
        if !self.quiet {
            self.out.diags.push(Diag {
                span,
                msg: msg.into(),
                severity: Severity::Error,
                unnecessary: false,
            });
        }
    }

    fn hint(&mut self, span: Span, msg: impl Into<String>) {
        if !self.quiet {
            self.out.diags.push(Diag {
                span,
                msg: msg.into(),
                severity: Severity::Hint,
                unnecessary: false,
            });
        }
    }

    fn show(&self, t: &Type) -> String {
        self.an.store.show(t)
    }

    fn is_a(&self, a: &Type, b: &Type) -> bool {
        self.an.store.is_a(a, b)
    }

    fn mismatch(&self, got: &Type, exp: &Type) -> String {
        if matches!(got, Type::StrLit(_)) && matches!(exp, Type::Enum(_)) {
            format!("{} is not a member of {}", self.show(got), self.show(exp))
        } else {
            format!("got {}, expected {}", self.show(got), self.show(exp))
        }
    }

    fn text(&self, span: Span) -> &str {
        &self.src[span.range()]
    }

    fn new_def(
        &mut self,
        name: &str,
        kind: DefKind,
        span: Span,
        ty: Type,
        decl_start: u32,
    ) -> DefId {
        self.an.defs.push(Def {
            name: Rc::from(name),
            kind,
            module: self.m,
            span,
            ty,
            decl_start,
            container: None,
            is_const: false,
            used: false,
            written: false,
        });
        (self.an.defs.len() - 1) as DefId
    }

    fn add_ref(&mut self, span: Span, def: DefId, kind: RefKind) {
        if span.is_empty() {
            return;
        }
        self.out.refs.push(RefRec { span, def, kind });
        let d = &mut self.an.defs[def as usize];
        match kind {
            RefKind::Read => d.used = true,
            RefKind::Write => d.written = true,
            RefKind::Decl => {}
        }
    }

    fn push_scope(&mut self, span: Option<Span>, warn_unused: bool) {
        let rec = span.map(|span| {
            self.out.scopes.push(ScopeRec {
                span,
                entries: Vec::new(),
            });
            self.out.scopes.len() - 1
        });
        self.scopes.push(Scope {
            vars: HashMap::new(),
            rec,
            declared: Vec::new(),
            warn_unused,
        });
    }

    fn pop_scope(&mut self) {
        let s = self.scopes.pop().expect("scope underflow");
        if !s.warn_unused || self.is_decl || self.quiet {
            return;
        }
        for d in s.declared {
            let def = &self.an.defs[d as usize];
            if def.used || def.written || def.name.starts_with('_') || def.name.as_ref() == "self" {
                continue;
            }
            let what = match def.kind {
                DefKind::Local => match def.ty {
                    Type::Function(_) => "function",
                    _ => "variable",
                },
                DefKind::LocalFunction => "function",
                DefKind::Param => "argument",
                DefKind::Type => "type",
                _ => continue,
            };
            let msg = format!("unused {} {}: {}", what, def.name, self.show(&def.ty));
            let span = def.span;
            self.out.diags.push(Diag {
                span,
                msg,
                severity: Severity::Warning,
                unnecessary: true,
            });
        }
    }

    /// Binds a name in the innermost scope.
    fn bind(&mut self, name: &str, slot: VarSlot, visible_from: u32, track: bool) {
        let def = slot.def;
        let scope = self.scopes.last_mut().unwrap();
        let key: Rc<str> = Rc::from(name);
        scope.vars.insert(key.clone(), slot);
        if track {
            scope.declared.push(def);
        }
        // record in the innermost scope that has a record
        for s in self.scopes.iter().rev() {
            if let Some(r) = s.rec {
                self.out.scopes[r].entries.push((key, def, visible_from));
                break;
            }
        }
    }

    fn declare_local(
        &mut self,
        name: &Name,
        kind: DefKind,
        ty: Type,
        decl_start: u32,
        is_const: bool,
    ) -> DefId {
        let def = self.new_def(&name.text, kind, name.span, ty.clone(), decl_start);
        self.an.defs[def as usize].is_const = is_const;
        self.add_ref(name.span, def, RefKind::Decl);
        if !name.is_missing() {
            let track = matches!(
                kind,
                DefKind::Local | DefKind::LocalFunction | DefKind::Param | DefKind::Type
            );
            self.bind(
                &name.text,
                VarSlot {
                    def,
                    ty,
                    is_const,
                    narrowed: false,
                },
                name.span.start,
                track,
            );
        }
        def
    }

    fn declare_global(
        &mut self,
        name: &Name,
        kind: DefKind,
        ty: Type,
        decl_start: u32,
        is_const: bool,
    ) -> DefId {
        if let Some(existing) = self.an.globals.get(name.text.as_str()).cloned() {
            let def_mod = self.an.defs[existing.def as usize].module;
            if def_mod != self.m {
                self.add_ref(name.span, existing.def, RefKind::Write);
                return existing.def;
            }
        }
        let def = self.new_def(&name.text, kind, name.span, ty.clone(), decl_start);
        self.an.defs[def as usize].is_const = is_const;
        self.add_ref(name.span, def, RefKind::Decl);
        if !name.is_missing() {
            self.an.globals.insert(
                Rc::from(name.text.as_str()),
                VarSlot {
                    def,
                    ty,
                    is_const,
                    narrowed: false,
                },
            );
        }
        def
    }

    fn set_binding_type(&mut self, name: &str, def: DefId, ty: Type, global: bool) {
        self.an.defs[def as usize].ty = ty.clone();
        if global {
            if let Some(s) = self.an.globals.get_mut(name) {
                if s.def == def {
                    s.ty = ty;
                }
            }
            return;
        }
        for s in self.scopes.iter_mut().rev() {
            if let Some(slot) = s.vars.get_mut(name) {
                if slot.def == def {
                    slot.ty = ty;
                    return;
                }
            }
        }
    }

    fn lookup(&self, name: &str) -> Option<VarSlot> {
        for s in self.scopes.iter().rev() {
            if let Some(v) = s.vars.get(name) {
                return Some(v.clone());
            }
        }
        self.an.globals.get(name).cloned()
    }

    fn lookup_or_load(&mut self, name: &str) -> Option<VarSlot> {
        if let Some(s) = self.lookup(name) {
            return Some(s);
        }
        if let Some(p) = self.host.find_global(name) {
            if p != self.path && !self.an.by_path.contains_key(&p) {
                self.an.load(self.host, &p);
                return self.lookup(name);
            }
        }
        None
    }

    fn use_var(&mut self, name: &Name, kind: RefKind) -> Option<VarSlot> {
        if name.is_missing() {
            return None;
        }
        let slot = self.lookup_or_load(&name.text)?;
        self.add_ref(name.span, slot.def, kind);
        Some(slot)
    }

    fn is_builtin_def(&self, def: DefId) -> bool {
        let m = self.an.defs[def as usize].module;
        self.an.modules[m as usize].is_builtin
    }

    // =================================================================== types

    fn resolve_type(&mut self, te: &TypeExpr) -> Type {
        match &te.kind {
            TypeExprKind::Error => Type::Unknown,
            TypeExprKind::Nil => Type::Nil,
            TypeExprKind::Array(e) => Type::Array(Rc::new(self.resolve_type(e))),
            TypeExprKind::Map(k, v) => {
                let k = self.resolve_type(k);
                let v = self.resolve_type(v);
                Type::Map(Rc::new(k), Rc::new(v))
            }
            TypeExprKind::Tuple(ts) => {
                let v: Vec<Type> = ts.iter().map(|t| self.resolve_type(t)).collect();
                Type::Tuple(v.into())
            }
            TypeExprKind::Union(ts) => {
                let v: Vec<Type> = ts.iter().map(|t| self.resolve_type(t)).collect();
                union_of(v)
            }
            TypeExprKind::Function(f) => Type::Function(Rc::new(self.resolve_fn_type(f))),
            TypeExprKind::Nominal { names, args } => self.resolve_nominal(names, args, te.span),
        }
    }

    fn resolve_nominal(&mut self, names: &[Name], args: &[TypeExpr], span: Span) -> Type {
        let first = &names[0];
        if names.len() == 1 {
            let builtin = match first.text.as_str() {
                "any" => Some(Type::Any),
                "number" => Some(Type::Number),
                "integer" => Some(Type::Integer),
                "string" => Some(Type::String),
                "boolean" => Some(Type::Boolean),
                "thread" => Some(Type::Thread),
                "userdata" => Some(Type::Userdata),
                "nil" => Some(Type::Nil),
                "table" => Some(Type::Map(Rc::new(Type::Any), Rc::new(Type::Any))),
                "self" => Some(self.self_types.last().cloned().unwrap_or(Type::Unknown)),
                _ => None,
            };
            if let Some(t) = builtin {
                if args.is_empty() {
                    return t;
                }
            }
        }
        let Some(mut slot) = self.use_var(first, RefKind::Read) else {
            let full: Vec<&str> = names.iter().map(|n| n.text.as_str()).collect();
            self.err(first.span, format!("unknown type {}", full.join(".")));
            return Type::Unknown;
        };
        if self.pending_aliases.contains_key(&slot.def) {
            self.force_alias(slot.def);
            if let Some(s) = self.lookup(&first.text) {
                slot = s;
            }
        }
        let mut cur = slot.ty;
        let is_type = matches!(cur, Type::TypeDecl(_));
        if names.len() == 1 && !is_type && !matches!(cur, Type::Unknown) {
            self.err(first.span, format!("{} is not a type", first.text));
            return Type::Unknown;
        }
        for n in &names[1..] {
            let base = match &cur {
                Type::TypeDecl(inner) => (**inner).clone(),
                other => other.clone(),
            };
            match base {
                Type::Record(r, rargs) => match self.an.store.field(r, &rargs, &n.text) {
                    Some((t, def)) => {
                        if let Some(d) = def {
                            self.add_ref(n.span, d, RefKind::Read);
                        }
                        cur = t;
                    }
                    None => {
                        if self.an.store.records[r as usize].open {
                            return Type::Unknown;
                        }
                        let full: Vec<&str> = names.iter().map(|n| n.text.as_str()).collect();
                        self.err(n.span, format!("unknown type {}", full.join(".")));
                        return Type::Unknown;
                    }
                },
                _ => return Type::Unknown,
            }
        }
        let base = match cur {
            Type::TypeDecl(inner) => (*inner).clone(),
            Type::Unknown => return Type::Unknown,
            _ => {
                let full: Vec<&str> = names.iter().map(|n| n.text.as_str()).collect();
                self.err(span, format!("{} is not a type", full.join(".")));
                return Type::Unknown;
            }
        };
        let targs: Vec<Type> = args.iter().map(|a| self.resolve_type(a)).collect();
        match base {
            Type::Record(r, _) if !targs.is_empty() => Type::Record(r, targs.into()),
            Type::GenericAlias(a) => {
                let info = self.an.store.aliases[a as usize].clone();
                let mut s = Subst::new();
                for (i, p) in info.params.iter().enumerate() {
                    s.insert(p.id, targs.get(i).cloned().unwrap_or(Type::Unknown));
                }
                subst(&info.body, &s)
            }
            other => other,
        }
    }

    /// Binds type parameters as type names in the current scope.
    fn bind_type_params(&mut self, tps: &[TypeParamExpr]) -> Vec<TypeParam> {
        let mut out = Vec::new();
        for tp in tps {
            let id = self.an.store.new_tv();
            let name: Rc<str> = Rc::from(tp.name.text.as_str());
            let ty = Type::TypeDecl(Rc::new(Type::TypeVar(id, name.clone())));
            let def = self.new_def(
                &tp.name.text,
                DefKind::TypeParam,
                tp.name.span,
                ty.clone(),
                tp.name.span.start,
            );
            self.add_ref(tp.name.span, def, RefKind::Decl);
            self.bind(
                &tp.name.text,
                VarSlot {
                    def,
                    ty,
                    is_const: true,
                    narrowed: false,
                },
                tp.name.span.start,
                false,
            );
            out.push(TypeParam { name, id });
        }
        for tp in tps {
            if let Some(c) = &tp.constraint {
                self.resolve_type(c);
            }
        }
        out
    }

    /// Re-binds existing type parameters (for function bodies).
    fn rebind_type_params(&mut self, tps: &[TypeParam]) {
        for tp in tps {
            if let Some(slot) = self.scopes.iter().rev().find_map(|s| s.vars.get(&tp.name)) {
                if matches!(&slot.ty, Type::TypeDecl(t) if matches!(**t, Type::TypeVar(id, _) if id == tp.id))
                {
                    continue;
                }
            }
            let ty = Type::TypeDecl(Rc::new(Type::TypeVar(tp.id, tp.name.clone())));
            let def = self.new_def(&tp.name, DefKind::TypeParam, Span::default(), ty.clone(), 0);
            self.bind(
                &tp.name,
                VarSlot {
                    def,
                    ty,
                    is_const: true,
                    narrowed: false,
                },
                0,
                false,
            );
        }
    }

    fn resolve_fn_type(&mut self, f: &FnTypeExpr) -> FnType {
        if f.bare {
            return FnType {
                type_params: Vec::new(),
                params: Vec::new(),
                varargs: Some(Type::Any),
                rets: vec![Type::Any],
                rets_va: true,
                is_method: false,
            };
        }
        let generic = !f.type_params.is_empty();
        if generic {
            self.push_scope(None, false);
        }
        let type_params = self.bind_type_params(&f.type_params);
        let params: Vec<Param> = f
            .params
            .iter()
            .map(|p| Param {
                name: p.name.as_ref().map(|n| Rc::from(n.text.as_str())),
                ty: self.resolve_type(&p.ty),
                opt: p.opt,
            })
            .collect();
        let varargs = f.varargs.as_ref().map(|t| self.resolve_type(t));
        let rets: Vec<Type> = f.rets.types.iter().map(|t| self.resolve_type(t)).collect();
        if generic {
            self.scopes.pop();
        }
        let is_method = params
            .first()
            .is_some_and(|p| p.name.as_deref() == Some("self"));
        FnType {
            type_params,
            params,
            varargs,
            rets,
            rets_va: f.rets.varargs,
            is_method,
        }
    }

    // =================================================================== hoisting

    /// Pre-declares the type declarations of a block (so they can reference
    /// each other regardless of order) and record functions.
    fn hoist(&mut self, stmts: &[Stmt]) {
        let mut records: Vec<(RecId, &RecordBody)> = Vec::new();
        let mut aliases: Vec<DefId> = Vec::new();
        let late = late_type_names(stmts);
        for stmt in stmts {
            let StmtKind::TypeDecl {
                is_global,
                name,
                type_params,
                def,
            } = &stmt.kind
            else {
                continue;
            };
            if name.is_missing() {
                continue;
            }
            self.hoisted.insert(stmt.span.start);
            if self.quiet
                && *is_global
                && matches!(name.text.as_str(), "any" | "thread" | "userdata")
            {
                continue;
            }
            let kind = if *is_global {
                DefKind::Global
            } else {
                DefKind::Type
            };
            match &**def {
                TypeDef::Record(body) => {
                    let first = self.an.store.records.len() as RecId;
                    let rid = self.record_shell(&name.text, body.is_interface, type_params);
                    let args = self.record_args(rid);
                    let ty = Type::TypeDecl(Rc::new(Type::Record(rid, args)));
                    let d = self.declare_type_name(name, kind, ty, stmt.span.start, *is_global);
                    self.an.store.records[rid as usize].def = Some(d);
                    self.declare_nested(rid, body);
                    if late.contains(name.text.as_str()) {
                        let ids = first..self.an.store.records.len() as RecId;
                        self.deferred_rids.extend(ids.clone());
                        self.deferred
                            .insert(stmt.span.start, Deferred::Record(rid, ids));
                    } else {
                        records.push((rid, body));
                    }
                }
                TypeDef::Enum(members) => {
                    let eid = self.new_enum(&name.text, members);
                    let ty = Type::TypeDecl(Rc::new(Type::Enum(eid)));
                    let d = self.declare_type_name(name, kind, ty, stmt.span.start, *is_global);
                    self.an.store.enums[eid as usize].def = Some(d);
                }
                TypeDef::Alias(te) if matches!(te.kind, TypeExprKind::Error) && *is_global => {
                    // forward declaration `global type X`
                    if self.lookup(&name.text).is_none() {
                        self.declare_type_name(
                            name,
                            kind,
                            Type::TypeDecl(Rc::new(Type::Unknown)),
                            stmt.span.start,
                            true,
                        );
                    }
                }
                TypeDef::Alias(_) | TypeDef::Require(_) => {
                    let placeholder = Type::TypeDecl(Rc::new(Type::Unknown));
                    let d = self.declare_type_name(
                        name,
                        kind,
                        placeholder,
                        stmt.span.start,
                        *is_global,
                    );
                    self.pending_aliases.insert(
                        d,
                        PendingAlias {
                            name: name.text.clone(),
                            tps: type_params.clone(),
                            def: (**def).clone(),
                            global: *is_global,
                        },
                    );
                    if late.contains(name.text.as_str()) {
                        self.deferred.insert(stmt.span.start, Deferred::Alias(d));
                    } else {
                        aliases.push(d);
                    }
                }
            }
        }
        for d in aliases {
            self.force_alias(d);
        }
        for (rid, body) in records {
            self.fill_record(rid, body);
        }
        self.prescan_record_fns(stmts, None);
    }

    /// `function R.f()` adds `f` to `R` (visible to earlier code). With
    /// `only`, handles just the records in that id range (a deferred record
    /// that has just been filled); otherwise skips deferred records.
    fn prescan_record_fns(&mut self, stmts: &[Stmt], only: Option<&std::ops::Range<RecId>>) {
        for stmt in stmts {
            let StmtKind::Function {
                path, method, func, ..
            } = &stmt.kind
            else {
                continue;
            };
            if path.len() < 2 || path.iter().any(|n| n.is_missing()) {
                continue;
            }
            let Some(owner) = self.owner_type_quiet(&path[..path.len() - 1]) else {
                continue;
            };
            let (rid, args) = match &owner {
                Type::TypeDecl(t) => match &**t {
                    Type::Record(r, a) => (*r, a.clone()),
                    _ => continue,
                },
                Type::Record(r, a) => (*r, a.clone()),
                _ => continue,
            };
            let wanted = match only {
                Some(ids) => ids.contains(&rid),
                None => !self.deferred_rids.contains(&rid),
            };
            if !wanted {
                continue;
            }
            let fname = &path[path.len() - 1];
            let self_ty = if *method {
                Some(Type::Record(rid, args.clone()))
            } else {
                None
            };
            let existing = self.an.store.field(rid, &args, &fname.text);
            let expected = match &existing {
                Some((Type::Function(f), _)) => Some(f.clone()),
                _ => None,
            };
            let sig = Rc::new(self.func_sig(func, self_ty, expected.as_deref()));
            match existing {
                Some((_, def)) => {
                    self.presigs.insert(stmt.span.start, (sig, def));
                }
                None => {
                    let d = self.new_def(
                        &fname.text,
                        DefKind::Field,
                        fname.span,
                        Type::Function(sig.clone()),
                        stmt.span.start,
                    );
                    self.an.defs[d as usize].container =
                        Some(self.an.store.records[rid as usize].name.clone());
                    self.an.store.add_field(
                        rid,
                        Rc::from(fname.text.as_str()),
                        Type::Function(sig.clone()),
                        Some(d),
                    );
                    self.presigs.insert(stmt.span.start, (sig, Some(d)));
                }
            }
        }
    }

    fn record_shell(
        &mut self,
        name: &str,
        is_interface: bool,
        type_params: &[TypeParamExpr],
    ) -> RecId {
        let rid = self.an.store.new_record(RecordInfo {
            name: Rc::from(name),
            is_interface,
            ..Default::default()
        });
        let tps: Vec<TypeParam> = type_params
            .iter()
            .map(|tp| TypeParam {
                name: Rc::from(tp.name.text.as_str()),
                id: self.an.store.new_tv(),
            })
            .collect();
        self.an.store.records[rid as usize].type_params = tps;
        rid
    }

    fn record_args(&self, rid: RecId) -> Rc<[Type]> {
        self.an.store.records[rid as usize]
            .type_params
            .iter()
            .map(|p| Type::TypeVar(p.id, p.name.clone()))
            .collect::<Vec<_>>()
            .into()
    }

    fn new_enum(&mut self, name: &str, members: &[(String, Span)]) -> u32 {
        let eid = self.an.store.enums.len() as u32;
        self.an.store.enums.push(EnumInfo {
            name: Rc::from(name),
            members: members.iter().map(|(m, _)| Rc::from(m.as_str())).collect(),
            def: None,
        });
        eid
    }

    /// Resolves a pending (hoisted) type alias now.
    fn force_alias(&mut self, d: DefId) {
        let Some(p) = self.pending_aliases.remove(&d) else {
            return;
        };
        let ty = match &p.def {
            TypeDef::Alias(te) => self.resolve_alias(&p.name, &p.tps, te),
            TypeDef::Require(e) => match self.infer(e, None) {
                t @ Type::TypeDecl(_) => t,
                Type::Unknown => Type::TypeDecl(Rc::new(Type::Unknown)),
                other => Type::TypeDecl(Rc::new(other)),
            },
            _ => return,
        };
        self.set_binding_type(&p.name, d, ty, p.global);
    }

    fn declare_type_name(
        &mut self,
        name: &Name,
        kind: DefKind,
        ty: Type,
        start: u32,
        global: bool,
    ) -> DefId {
        if global {
            self.declare_global(name, kind, ty, start, true)
        } else {
            self.declare_local(name, kind, ty, start, true)
        }
    }

    fn resolve_alias(&mut self, name: &str, tps: &[TypeParamExpr], te: &TypeExpr) -> Type {
        if tps.is_empty() {
            let t = self.resolve_type(te);
            return Type::TypeDecl(Rc::new(t));
        }
        self.push_scope(None, false);
        let params = self.bind_type_params(tps);
        let body = self.resolve_type(te);
        self.scopes.pop();
        let aid = self.an.store.aliases.len() as u32;
        self.an.store.aliases.push(AliasInfo {
            name: Rc::from(name),
            params,
            body,
        });
        Type::TypeDecl(Rc::new(Type::GenericAlias(aid)))
    }

    /// Resolves `a.b.c` of a record-function owner without recording anything.
    fn owner_type_quiet(&self, path: &[Name]) -> Option<Type> {
        let slot = self.lookup(&path[0].text)?;
        let mut cur = slot.ty;
        for n in &path[1..] {
            let base = match &cur {
                Type::TypeDecl(t) => (**t).clone(),
                t => t.clone(),
            };
            match base {
                Type::Record(r, args) => cur = self.an.store.field(r, &args, &n.text)?.0,
                _ => return None,
            }
        }
        Some(cur)
    }

    /// Creates shells for the nested types of a record (recursively) and
    /// registers them as fields, so that they can be referenced before the
    /// record body is filled.
    fn declare_nested(&mut self, rid: RecId, body: &RecordBody) {
        let rec_name = self.an.store.records[rid as usize].name.clone();
        for entry in &body.entries {
            let RecordEntry::Nested {
                name,
                type_params,
                def,
                start,
            } = entry
            else {
                continue;
            };
            if name.is_missing() {
                continue;
            }
            match &**def {
                TypeDef::Record(nb) => {
                    let nid = self.record_shell(&name.text, nb.is_interface, type_params);
                    let ty = Type::TypeDecl(Rc::new(Type::Record(nid, self.record_args(nid))));
                    let d = self.nested_type_def(rid, &rec_name, name, ty, *start);
                    self.an.store.records[nid as usize].def = Some(d);
                    self.declare_nested(nid, nb);
                }
                TypeDef::Enum(members) => {
                    let eid = self.new_enum(&name.text, members);
                    let ty = Type::TypeDecl(Rc::new(Type::Enum(eid)));
                    let d = self.nested_type_def(rid, &rec_name, name, ty, *start);
                    self.an.store.enums[eid as usize].def = Some(d);
                }
                TypeDef::Alias(_) | TypeDef::Require(_) => {
                    self.nested_type_def(
                        rid,
                        &rec_name,
                        name,
                        Type::TypeDecl(Rc::new(Type::Unknown)),
                        *start,
                    );
                }
            }
        }
    }

    fn fill_record(&mut self, rid: RecId, body: &RecordBody) {
        let rec_name = self.an.store.records[rid as usize].name.clone();
        let tps = self.an.store.records[rid as usize].type_params.clone();
        let args = self.record_args(rid);
        self.push_scope(None, false);
        self.rebind_type_params(&tps);
        self.self_types.push(Type::Record(rid, args));

        // nested type names are visible inside the record body
        let nested: Vec<(Rc<str>, Type, Option<DefId>)> = self.an.store.records[rid as usize]
            .fields
            .iter()
            .filter(|f| matches!(f.ty, Type::TypeDecl(_)))
            .map(|f| (f.name.clone(), f.ty.clone(), f.def))
            .collect();
        for (n, ty, def) in nested {
            if let Some(def) = def {
                self.scopes.last_mut().unwrap().vars.insert(
                    n,
                    VarSlot {
                        def,
                        ty,
                        is_const: true,
                        narrowed: false,
                    },
                );
            }
        }
        // nested aliases
        for entry in &body.entries {
            let RecordEntry::Nested {
                name,
                type_params,
                def,
                ..
            } = entry
            else {
                continue;
            };
            if name.is_missing() {
                continue;
            }
            let ty = match &**def {
                TypeDef::Alias(te) => self.resolve_alias(&name.text, type_params, te),
                TypeDef::Require(e) => match self.infer(e, None) {
                    t @ Type::TypeDecl(_) => t,
                    other => Type::TypeDecl(Rc::new(other)),
                },
                _ => continue,
            };
            if let Some((_, Some(d))) = self.an.store.field(rid, &[], &name.text) {
                self.an.defs[d as usize].ty = ty.clone();
            }
            self.an.store.set_field_type(rid, &name.text, ty.clone());
            if let Some(slot) = self
                .scopes
                .last_mut()
                .unwrap()
                .vars
                .get_mut(name.text.as_str())
            {
                slot.ty = ty;
            }
        }

        if let Some(e) = &body.array_elem {
            let t = self.resolve_type(e);
            self.an.store.records[rid as usize].array_elem = Some(t);
        }
        let ifaces: Vec<Type> = body
            .interfaces
            .iter()
            .map(|t| self.resolve_type(t))
            .collect();
        if self.an.store.records[rid as usize].array_elem.is_none() {
            for i in &ifaces {
                if let Type::Record(ir, iargs) = i {
                    if let Some(e) = self.an.store.array_elem(*ir, iargs) {
                        self.an.store.records[rid as usize].array_elem = Some(e);
                        break;
                    }
                }
            }
        }
        self.an.store.records[rid as usize].interfaces = ifaces;
        self.an.store.records[rid as usize].is_userdata |= body.is_userdata;

        for entry in &body.entries {
            let RecordEntry::Field {
                name,
                ty,
                is_meta,
                start,
            } = entry
            else {
                continue;
            };
            if name.is_missing() {
                continue;
            }
            let mut t = self.resolve_type(ty);
            if let Type::Function(f) = &t {
                if f.params
                    .first()
                    .is_some_and(|p| p.name.as_deref() == Some("self"))
                    && !f.is_method
                {
                    let mut nf = (**f).clone();
                    nf.is_method = true;
                    t = Type::Function(Rc::new(nf));
                }
            }
            if *is_meta {
                let key: Rc<str> = Rc::from(name.text.as_str());
                let rec = &mut self.an.store.records[rid as usize];
                let merged = match rec.meta.remove(&key) {
                    Some(old @ Type::Function(_)) => Type::Poly(Rc::from(vec![old, t])),
                    Some(Type::Poly(ps)) => {
                        let mut v = ps.to_vec();
                        v.push(t);
                        Type::Poly(v.into())
                    }
                    _ => t,
                };
                rec.meta.insert(key, merged);
                continue;
            }
            let d = self.new_def(&name.text, DefKind::Field, name.span, t.clone(), *start);
            self.an.defs[d as usize].container = Some(rec_name.clone());
            self.add_ref(name.span, d, RefKind::Decl);
            if !self
                .an
                .store
                .add_field(rid, Rc::from(name.text.as_str()), t, Some(d))
            {
                self.err(
                    name.span,
                    format!(
                        "attempt to redeclare field '{}' (only functions can be overloaded)",
                        name.text
                    ),
                );
            }
        }

        for entry in &body.entries {
            let RecordEntry::Nested { name, def, .. } = entry else {
                continue;
            };
            let TypeDef::Record(nb) = &**def else {
                continue;
            };
            if let Some((Type::TypeDecl(t), _)) = self.an.store.field(rid, &[], &name.text) {
                if let Type::Record(nid, _) = *t {
                    self.fill_record(nid, nb);
                }
            }
        }
        self.self_types.pop();
        self.scopes.pop();
    }

    /// Checks `where` clauses (in program order, so they can use functions
    /// declared before the record).
    fn check_where_clauses(&mut self, rid: RecId, body: &RecordBody) {
        if let Some(w) = &body.where_clause {
            let self_ty = Type::Record(rid, self.record_args(rid));
            self.push_scope(None, false);
            let def = self.new_def(
                "self",
                DefKind::Param,
                Span::default(),
                self_ty.clone(),
                w.span.start,
            );
            self.an.defs[def as usize].used = true;
            self.scopes.last_mut().unwrap().vars.insert(
                Rc::from("self"),
                VarSlot {
                    def,
                    ty: self_ty,
                    is_const: true,
                    narrowed: false,
                },
            );
            self.infer(w, None);
            self.scopes.pop();
        }
        for entry in &body.entries {
            let RecordEntry::Nested { name, def, .. } = entry else {
                continue;
            };
            let TypeDef::Record(nb) = &**def else {
                continue;
            };
            if let Some((Type::TypeDecl(t), _)) = self.an.store.field(rid, &[], &name.text) {
                if let Type::Record(nid, _) = *t {
                    self.check_where_clauses(nid, nb);
                }
            }
        }
    }

    fn nested_type_def(
        &mut self,
        rid: RecId,
        rec_name: &Rc<str>,
        name: &Name,
        ty: Type,
        start: u32,
    ) -> DefId {
        let d = self.new_def(&name.text, DefKind::Type, name.span, ty.clone(), start);
        self.an.defs[d as usize].container = Some(rec_name.clone());
        self.add_ref(name.span, d, RefKind::Decl);
        if !self
            .an
            .store
            .add_field(rid, Rc::from(name.text.as_str()), ty, Some(d))
        {
            self.err(
                name.span,
                format!(
                    "attempt to redeclare field '{}' (only functions can be overloaded)",
                    name.text
                ),
            );
        }
        d
    }

    // =================================================================== functions

    /// Computes the type of a function from its signature.
    fn func_sig(
        &mut self,
        f: &FuncBody,
        self_ty: Option<Type>,
        expected: Option<&FnType>,
    ) -> FnType {
        self.push_scope(None, false);
        let type_params = self.bind_type_params(&f.type_params);
        let mut params = Vec::new();
        let mut varargs = None;
        let offset = usize::from(self_ty.is_some());
        if let Some(st) = &self_ty {
            params.push(Param {
                name: Some(Rc::from("self")),
                ty: st.clone(),
                opt: false,
            });
        }
        for (i, p) in f.params.iter().enumerate() {
            let exp_param = expected.and_then(|e| {
                e.params
                    .get(i + offset)
                    .map(|p| p.ty.clone())
                    .or_else(|| e.varargs.clone())
            });
            if p.is_varargs {
                let t = match &p.ty {
                    Some(t) => self.resolve_type(t),
                    None => expected
                        .and_then(|e| e.varargs.clone())
                        .unwrap_or(Type::Unknown),
                };
                varargs = Some(t);
                continue;
            }
            let ty = match &p.ty {
                Some(t) => self.resolve_type(t),
                None => exp_param.unwrap_or(Type::Unknown),
            };
            params.push(Param {
                name: Some(Rc::from(p.name.text.as_str())),
                ty,
                opt: p.opt,
            });
        }
        let (rets, rets_va) = match (&f.rets, expected) {
            (Some(r), _) => (
                r.types.iter().map(|t| self.resolve_type(t)).collect(),
                r.varargs,
            ),
            (None, Some(e)) => (e.rets.clone(), e.rets_va),
            (None, None) => (Vec::new(), false),
        };
        self.scopes.pop();
        let is_method = self_ty.is_some()
            || params
                .first()
                .is_some_and(|p| p.name.as_deref() == Some("self"));
        FnType {
            type_params,
            params,
            varargs,
            rets,
            rets_va,
            is_method,
        }
    }

    fn func_body(&mut self, f: &FuncBody, sig: &FnType, has_self: bool) {
        self.push_scope(Some(f.span), true);
        self.rebind_type_params(&sig.type_params);
        // re-bind the type param names to their declaration spans for navigation
        let mut pi = 0;
        if has_self {
            if let Some(p) = sig.params.first() {
                let def = self.new_def(
                    "self",
                    DefKind::Param,
                    Span::default(),
                    p.ty.clone(),
                    f.span.start,
                );
                self.an.defs[def as usize].used = true;
                self.bind(
                    "self",
                    VarSlot {
                        def,
                        ty: p.ty.clone(),
                        is_const: false,
                        narrowed: false,
                    },
                    f.span.start,
                    false,
                );
            }
            pi = 1;
        }
        for p in &f.params {
            if p.is_varargs {
                continue;
            }
            let ty = sig
                .params
                .get(pi)
                .map(|p| p.ty.clone())
                .unwrap_or(Type::Unknown);
            pi += 1;
            self.declare_local(&p.name, DefKind::Param, ty, f.span.start, false);
        }
        self.fns.push(FnCtx {
            rets: Some((sig.rets.clone(), sig.rets_va)),
            varargs: sig.varargs.clone(),
        });
        self.block_stmts(&f.body.stmts);
        self.fns.pop();
        self.pop_scope();
    }

    fn function_value(&mut self, f: &FuncBody, expected: Option<&Type>) -> Type {
        let exp_fn = match expected {
            Some(Type::Function(ef)) => Some(ef.clone()),
            Some(Type::Union(ts)) => ts.iter().find_map(|t| match t {
                Type::Function(ef) => Some(ef.clone()),
                _ => None,
            }),
            _ => None,
        };
        let sig = Rc::new(self.func_sig(f, None, exp_fn.as_deref()));
        self.func_body(f, &sig, false);
        Type::Function(sig)
    }

    // =================================================================== statements

    fn block(&mut self, b: &Block) {
        self.push_scope(Some(b.span), true);
        self.block_stmts(&b.stmts);
        self.pop_scope();
    }

    fn block_stmts(&mut self, stmts: &[Stmt]) {
        self.hoist(stmts);
        for s in stmts {
            self.stmt(s);
            if let Some(ids) = self.prescan_after.take() {
                self.prescan_record_fns(stmts, Some(&ids));
            }
        }
    }

    fn stmt(&mut self, s: &Stmt) {
        match &s.kind {
            StmtKind::Local {
                names,
                types,
                values,
            } => self.local_decl(s, names, types.as_deref(), values, false),
            StmtKind::Global {
                names,
                types,
                values,
            } => self.local_decl(s, names, types.as_deref(), values, true),
            StmtKind::LocalFunction { name, func } => {
                let sig = Rc::new(self.func_sig(func, None, None));
                self.declare_local(
                    name,
                    DefKind::LocalFunction,
                    Type::Function(sig.clone()),
                    s.span.start,
                    false,
                );
                self.func_body(func, &sig, false);
            }
            StmtKind::Macroexp { name, func } => {
                let sig = Rc::new(self.func_sig(func, None, None));
                let d = self.declare_local(
                    name,
                    DefKind::LocalFunction,
                    Type::Function(sig),
                    s.span.start,
                    true,
                );
                self.an.defs[d as usize].used = true;
            }
            StmtKind::Function {
                path,
                method,
                func,
                explicit_global,
            } => self.function_stmt(s, path, *method, func, *explicit_global),
            StmtKind::TypeDecl { name, def, .. } => {
                if !self.hoisted.contains(&s.span.start) {
                    self.hoist(std::slice::from_ref(s));
                }
                match self.deferred.remove(&s.span.start) {
                    Some(Deferred::Alias(d)) => self.force_alias(d),
                    Some(Deferred::Record(rid, ids)) => {
                        if let TypeDef::Record(body) = &**def {
                            for r in ids.clone() {
                                self.deferred_rids.remove(&r);
                            }
                            self.fill_record(rid, body);
                            self.prescan_after = Some(ids);
                        }
                    }
                    None => {}
                }
                if let TypeDef::Record(body) = &**def {
                    if let Some(VarSlot {
                        ty: Type::TypeDecl(t),
                        ..
                    }) = self.lookup(&name.text)
                    {
                        if let Type::Record(rid, _) = *t {
                            self.check_where_clauses(rid, body);
                        }
                    }
                }
            }
            StmtKind::Assign { targets, values } => self.assign(targets, values),
            StmtKind::Expr(e) => {
                self.infer_multi(e, &[]);
                // `assert(x is T)` narrows the rest of the block
                if let ExprKind::Call { callee, args, .. } = &e.kind {
                    if let (ExprKind::Name(n), Some(cond)) = (&callee.kind, args.first()) {
                        if n.text == "assert"
                            && self
                                .lookup("assert")
                                .is_some_and(|s| self.is_builtin_def(s.def))
                        {
                            let (then_f, _) = self.facts(cond);
                            self.apply_facts(&then_f);
                        }
                    }
                }
            }
            StmtKind::Do(b) => self.block(b),
            StmtKind::While { cond, body } => {
                self.infer(cond, None);
                let (then_f, _) = self.facts(cond);
                self.push_scope(None, false);
                self.apply_facts(&then_f);
                self.block(body);
                self.scopes.pop();
            }
            StmtKind::Repeat { body, cond } => {
                // `until` can see the body's locals
                self.push_scope(
                    Some(Span {
                        start: body.span.start,
                        end: cond.span.end,
                    }),
                    true,
                );
                self.block_stmts(&body.stmts);
                self.infer(cond, None);
                self.pop_scope();
            }
            StmtKind::If { arms, else_ } => self.if_stmt(arms, else_.as_ref()),
            StmtKind::NumFor {
                var,
                start,
                end,
                step,
                body,
            } => {
                let mut tys = vec![self.infer(start, None), self.infer(end, None)];
                if let Some(st) = step {
                    tys.push(self.infer(st, None));
                }
                let t = if tys.iter().all(|t| matches!(t, Type::Integer)) {
                    Type::Integer
                } else if tys.iter().any(|t| t.is_unknownish()) {
                    Type::Unknown
                } else {
                    Type::Number
                };
                self.push_scope(
                    Some(Span {
                        start: var.span.start,
                        end: body.span.end,
                    }),
                    true,
                );
                self.declare_local(var, DefKind::LoopVar, t, s.span.start, false);
                self.block(body);
                self.pop_scope();
            }
            StmtKind::GenFor { vars, exprs, body } => {
                let m = self.infer_list(exprs, &[]);
                let iter = m.first();
                let rets: Multi = match &iter {
                    Type::Function(f) => Multi {
                        types: f.rets.clone(),
                        va: f.rets_va,
                    },
                    Type::Poly(fs) => match fs.first() {
                        Some(Type::Function(f)) => Multi {
                            types: f.rets.clone(),
                            va: f.rets_va,
                        },
                        _ => Multi::unknown(),
                    },
                    _ => Multi::unknown(),
                };
                self.push_scope(
                    Some(Span {
                        start: vars[0].span.start,
                        end: body.span.end,
                    }),
                    true,
                );
                for (i, v) in vars.iter().enumerate() {
                    let t = rets.get(i).unwrap_or(Type::Unknown);
                    if !matches!(t, Type::Unknown) && !v.is_missing() {
                        let label = format!(": {}", self.show(&t));
                        self.out.inlays.push((v.span.end, label));
                    }
                    self.declare_local(v, DefKind::LoopVar, t, s.span.start, false);
                }
                self.block(body);
                self.pop_scope();
            }
            StmtKind::Return(values) => self.return_stmt(s, values),
            StmtKind::Break | StmtKind::Goto(_) | StmtKind::Label(_) | StmtKind::Error => {}
        }
    }

    fn local_decl(
        &mut self,
        s: &Stmt,
        names: &[AttribName],
        types: Option<&[TypeExpr]>,
        values: &[Expr],
        global: bool,
    ) {
        let declared: Vec<Option<Type>> = match types {
            Some(ts) => {
                let mut v: Vec<Option<Type>> =
                    ts.iter().map(|t| Some(self.resolve_type(t))).collect();
                v.resize(names.len(), None);
                v
            }
            None => vec![None; names.len()],
        };
        let expected: Vec<Type> = declared
            .iter()
            .map(|d| d.clone().unwrap_or(Type::Unknown))
            .collect();
        // `local M = {}` / `local M = { a = 1 }`: an open record whose fields grow on assignment
        let mut open_rec: Option<RecId> = None;
        let vals = if values.len() == 1
            && names.len() == 1
            && declared[0].is_none()
            && self.is_open_table(&values[0])
        {
            let rid = self.open_record_from(&names[0].name.text, &values[0]);
            open_rec = Some(rid);
            Multi::one(Type::Record(rid, Rc::from(Vec::new())))
        } else {
            self.infer_list(values, &expected)
        };
        let ctx = if global {
            "in global declaration"
        } else {
            "in local declaration"
        };
        for (i, an) in names.iter().enumerate() {
            let val = vals.get(i);
            let is_const = an
                .attrib
                .as_ref()
                .is_some_and(|a| a.text == "const" || a.text == "close");
            let ty = match (&declared[i], &val) {
                (Some(d), Some(v)) => {
                    if !self.is_a(v, d) {
                        let span = values.get(i).map(|e| e.span).unwrap_or(an.name.span);
                        let msg = format!("{}: {}: {}", ctx, an.name.text, self.mismatch(v, d));
                        self.err(span, msg);
                    }
                    d.clone()
                }
                (Some(d), None) => d.clone(),
                (None, Some(v)) => {
                    let w = match v {
                        Type::Nil => Type::Unknown,
                        Type::TableLit(t)
                            if t.fields.is_empty() && t.array.is_empty() && t.keyed.is_empty() =>
                        {
                            Type::Unknown
                        }
                        other => widen(other),
                    };
                    if !matches!(
                        w,
                        Type::Unknown | Type::TypeDecl(_) | Type::Function(_) | Type::Poly(_)
                    ) && open_rec.is_none()
                    {
                        let label = format!(": {}", self.show(&w));
                        self.out.inlays.push((an.name.span.end, label));
                    }
                    w
                }
                (None, None) => Type::Unknown,
            };
            let d = if global {
                if let Some(existing) = self.lookup(&an.name.text) {
                    if !global
                        || self.an.globals.get(an.name.text.as_str()).map(|g| g.def)
                            != Some(existing.def)
                    {
                        // a local with the same name shadows; still declare the global
                    }
                }
                self.declare_global(&an.name, DefKind::Global, ty, s.span.start, is_const)
            } else {
                let d = self.declare_local(
                    &an.name,
                    DefKind::Local,
                    ty.clone(),
                    s.span.start,
                    is_const,
                );
                if let (Some(_), Some(v)) = (&declared[i], &val) {
                    let slot = VarSlot {
                        def: d,
                        ty: ty.clone(),
                        is_const,
                        narrowed: false,
                    };
                    self.narrow_on_assign(&an.name.text, &slot, &ty, v);
                }
                d
            };
            if let Some(rid) = open_rec {
                if self.an.store.records[rid as usize].def.is_none() {
                    self.an.store.records[rid as usize].def = Some(d);
                }
            }
        }
    }

    fn is_open_table(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Table(items) => items.iter().all(|i| matches!(i, TableItem::Named { .. })),
            _ => false,
        }
    }

    fn open_record_from(&mut self, name: &str, e: &Expr) -> RecId {
        let rid = self.an.store.new_record(RecordInfo {
            name: Rc::from(name),
            open: true,
            ..Default::default()
        });
        if let ExprKind::Table(items) = &e.kind {
            for item in items {
                if let TableItem::Named {
                    name: fname,
                    ty,
                    value,
                } = item
                {
                    let declared = ty.as_ref().map(|t| self.resolve_type(t));
                    let v = self.infer(value, declared.as_ref());
                    if let Some(d) = &declared {
                        if !self.is_a(&v, d) {
                            let msg = format!(
                                "in record field: {}: {}",
                                fname.text,
                                self.mismatch(&v, d)
                            );
                            self.err(value.span, msg);
                        }
                    }
                    let t = declared.unwrap_or_else(|| widen(&v));
                    let d = self.new_def(
                        &fname.text,
                        DefKind::Field,
                        fname.span,
                        t.clone(),
                        fname.span.start,
                    );
                    self.an.defs[d as usize].container = Some(Rc::from(name));
                    self.add_ref(fname.span, d, RefKind::Decl);
                    self.an
                        .store
                        .add_field(rid, Rc::from(fname.text.as_str()), t, Some(d));
                }
            }
        }
        rid
    }

    fn function_stmt(
        &mut self,
        s: &Stmt,
        path: &[Name],
        method: bool,
        func: &FuncBody,
        explicit_global: bool,
    ) {
        if path.len() == 1 {
            let name = &path[0];
            let sig = Rc::new(self.func_sig(func, None, None));
            let ty = Type::Function(sig.clone());
            let existing = if explicit_global {
                self.an.globals.get(name.text.as_str()).cloned()
            } else {
                self.lookup(&name.text)
            };
            match existing {
                Some(slot)
                    if !(explicit_global
                        && self.an.defs[slot.def as usize].module == self.m
                        && self.an.defs[slot.def as usize].span == name.span) =>
                {
                    self.add_ref(name.span, slot.def, RefKind::Write);
                    if self.an.defs[slot.def as usize].module == self.m
                        && matches!(slot.ty, Type::Unknown)
                    {
                        self.set_binding_type(
                            &name.text,
                            slot.def,
                            ty,
                            self.an
                                .globals
                                .get(name.text.as_str())
                                .is_some_and(|g| g.def == slot.def),
                        );
                    }
                }
                _ => {
                    self.declare_global(name, DefKind::GlobalFunction, ty, s.span.start, false);
                }
            }
            self.func_body(func, &sig, false);
            return;
        }
        // record function
        let owner_names = &path[..path.len() - 1];
        let fname = &path[path.len() - 1];
        let mut owner = match self.use_var(&owner_names[0], RefKind::Read) {
            Some(slot) => slot.ty,
            None => {
                if !owner_names[0].is_missing() {
                    self.err(
                        owner_names[0].span,
                        format!("unknown variable: {}", owner_names[0].text),
                    );
                }
                Type::Unknown
            }
        };
        for n in &owner_names[1..] {
            owner = match self.lookup_member(&owner, &n.text) {
                Lookup::Found(t, def) => {
                    if let Some(d) = def {
                        self.add_ref(n.span, d, RefKind::Read);
                    }
                    t
                }
                _ => Type::Unknown,
            };
        }
        let rec = match &owner {
            Type::TypeDecl(t) => match &**t {
                Type::Record(r, a) => Some((*r, a.clone())),
                _ => None,
            },
            Type::Record(r, a) => Some((*r, a.clone())),
            _ => None,
        };
        let self_ty = if method {
            Some(
                rec.as_ref()
                    .map(|(r, a)| Type::Record(*r, a.clone()))
                    .unwrap_or(Type::Unknown),
            )
        } else {
            None
        };
        let (sig, def) = match self.presigs.remove(&s.span.start) {
            Some((sig, def)) => (sig, def),
            None => {
                let expected =
                    rec.as_ref()
                        .and_then(|(r, a)| match self.an.store.field(*r, a, &fname.text) {
                            Some((Type::Function(f), _)) => Some(f),
                            _ => None,
                        });
                let sig = Rc::new(self.func_sig(func, self_ty.clone(), expected.as_deref()));
                let mut def = None;
                if let Some((r, a)) = &rec {
                    match self.an.store.field(*r, a, &fname.text) {
                        Some((_, d)) => def = d,
                        None => {
                            let d = self.new_def(
                                &fname.text,
                                DefKind::Field,
                                fname.span,
                                Type::Function(sig.clone()),
                                s.span.start,
                            );
                            self.an.defs[d as usize].container =
                                Some(self.an.store.records[*r as usize].name.clone());
                            self.an.store.add_field(
                                *r,
                                Rc::from(fname.text.as_str()),
                                Type::Function(sig.clone()),
                                Some(d),
                            );
                            def = Some(d);
                        }
                    }
                }
                (sig, def)
            }
        };
        if let Some(d) = def {
            let kind = if self.an.defs[d as usize].span == fname.span
                && self.an.defs[d as usize].module == self.m
            {
                RefKind::Decl
            } else {
                RefKind::Write
            };
            self.add_ref(fname.span, d, kind);
        }
        self.out.member_sites.push(MemberSite {
            dot: fname.span.start.saturating_sub(1),
            ty: owner.clone(),
            method,
        });
        self.func_body(func, &sig, method);
    }

    fn assign(&mut self, targets: &[Expr], values: &[Expr]) {
        enum Target {
            Var(String, VarSlot),
            Field(RecId, Name),
            Other,
        }
        let mut expected = Vec::new();
        let mut kinds = Vec::new();
        for t in targets {
            match &t.kind {
                ExprKind::Name(n) => match self.use_var(n, RefKind::Write) {
                    Some(slot) => {
                        if slot.is_const {
                            let attr = "const";
                            self.err(t.span, format!("cannot assign to <{attr}> variable"));
                        }
                        let declared = self.an.defs[slot.def as usize].ty.clone();
                        expected.push(declared);
                        kinds.push(Target::Var(n.text.clone(), slot));
                    }
                    None => {
                        self.err(n.span, format!("unknown variable: {}", n.text));
                        expected.push(Type::Unknown);
                        kinds.push(Target::Other);
                    }
                },
                ExprKind::Field { obj, name, dot } => {
                    let ot = self.infer(obj, None);
                    self.out.member_sites.push(MemberSite {
                        dot: *dot,
                        ty: ot.clone(),
                        method: false,
                    });
                    if name.is_missing() {
                        expected.push(Type::Unknown);
                        kinds.push(Target::Other);
                        continue;
                    }
                    match self.lookup_member(&ot, &name.text) {
                        Lookup::Found(ft, def) => {
                            if let Some(d) = def {
                                self.add_ref(name.span, d, RefKind::Write);
                            }
                            expected.push(match ft {
                                Type::TypeDecl(_) => Type::Unknown,
                                other => other,
                            });
                            kinds.push(Target::Other);
                        }
                        Lookup::Missing(rec_like) => {
                            let open = match &ot {
                                Type::Record(r, _) => Some(*r),
                                _ => None,
                            };
                            match open.filter(|r| self.an.store.records[*r as usize].open) {
                                Some(r) => kinds.push(Target::Field(r, name.clone())),
                                None => {
                                    self.index_error(&ot, obj, &name.text, name.span, rec_like);
                                    kinds.push(Target::Other);
                                }
                            }
                            expected.push(Type::Unknown);
                        }
                        Lookup::Lenient => {
                            if let Type::Record(r, _) = &ot {
                                if self.an.store.records[*r as usize].open {
                                    kinds.push(Target::Field(*r, name.clone()));
                                    expected.push(Type::Unknown);
                                    continue;
                                }
                            }
                            expected.push(Type::Unknown);
                            kinds.push(Target::Other);
                        }
                    }
                }
                ExprKind::Index { obj, key } => {
                    let ot = self.infer(obj, None);
                    let kt = self.infer(key, None);
                    let et = self.index_type(&ot, &kt, key, obj, true);
                    expected.push(et);
                    kinds.push(Target::Other);
                }
                _ => {
                    self.infer(t, None);
                    expected.push(Type::Unknown);
                    kinds.push(Target::Other);
                }
            }
        }
        let vals = self.infer_list(values, &expected);
        for (i, k) in kinds.iter().enumerate() {
            let Some(v) = vals.get(i) else { continue };
            match k {
                Target::Field(r, name) => {
                    let t = widen(&v);
                    let d = self.new_def(
                        &name.text,
                        DefKind::Field,
                        name.span,
                        t.clone(),
                        name.span.start,
                    );
                    self.an.defs[d as usize].container =
                        Some(self.an.store.records[*r as usize].name.clone());
                    self.add_ref(name.span, d, RefKind::Decl);
                    self.an
                        .store
                        .add_field(*r, Rc::from(name.text.as_str()), t, Some(d));
                }
                Target::Var(name, slot) => {
                    let exp = &expected[i];
                    if !self.is_a(&v, exp) {
                        let span = values.get(i).map(|e| e.span).unwrap_or(targets[i].span);
                        let msg = format!("in assignment: {}", self.mismatch(&v, exp));
                        self.err(span, msg);
                    }
                    // assignment ends previous narrowing...
                    if slot.narrowed {
                        let declared = self.an.defs[slot.def as usize].ty.clone();
                        for s in self.scopes.iter_mut().rev() {
                            if let Some(sl) = s.vars.get_mut(name.as_str()) {
                                if sl.def == slot.def {
                                    sl.ty = declared.clone();
                                    sl.narrowed = false;
                                }
                            }
                        }
                    }
                    // ...and narrows to the assigned type (like tl's flow typing)
                    self.narrow_on_assign(name, slot, exp, &v);
                }
                Target::Other => {
                    let exp = &expected[i];
                    if !self.is_a(&v, exp) {
                        let span = values.get(i).map(|e| e.span).unwrap_or(targets[i].span);
                        let msg = format!("in assignment: {}", self.mismatch(&v, exp));
                        self.err(span, msg);
                    }
                }
            }
        }
    }

    fn narrowable(&self, declared: &Type, v: &Type) -> bool {
        if matches!(
            v,
            Type::Unknown
                | Type::Nil
                | Type::Any
                | Type::TypeVar(..)
                | Type::TableLit(_)
                | Type::TypeDecl(_)
        ) {
            return false;
        }
        if !self.is_a(v, declared) {
            return false;
        }
        match declared {
            Type::Unknown | Type::Any | Type::Union(_) => true,
            Type::Record(r, _) => self.an.store.records[*r as usize].is_interface,
            _ => false,
        }
    }

    fn narrow_on_assign(&mut self, name: &str, slot: &VarSlot, declared: &Type, v: &Type) {
        if !self.narrowable(declared, v) {
            return;
        }
        let narrowed = VarSlot {
            def: slot.def,
            ty: widen(v),
            is_const: slot.is_const,
            narrowed: true,
        };
        self.scopes
            .last_mut()
            .unwrap()
            .vars
            .insert(Rc::from(name), narrowed);
    }

    fn if_stmt(&mut self, arms: &[(Expr, Block)], else_: Option<&Block>) {
        let mut pushed = 0;
        let mut first_else: Facts = Vec::new();
        for (i, (cond, body)) in arms.iter().enumerate() {
            self.infer(cond, None);
            let (then_f, else_f) = self.facts(cond);
            if i == 0 {
                first_else = else_f.clone();
            }
            self.push_scope(None, false);
            self.apply_facts(&then_f);
            self.block(body);
            self.scopes.pop();
            // following arms see the negation
            self.push_scope(None, false);
            pushed += 1;
            self.apply_facts(&else_f);
        }
        if let Some(b) = else_ {
            self.block(b);
        }
        for _ in 0..pushed {
            self.scopes.pop();
        }
        // `if not x is T then return end` narrows the rest of the block
        if arms.len() == 1 && else_.is_none() && block_exits(&arms[0].1) {
            self.apply_facts(&first_else);
        }
    }

    fn return_stmt(&mut self, s: &Stmt, values: &[Expr]) {
        let ctx_rets = self.fns.last().and_then(|f| f.rets.clone());
        let expected: Vec<Type> = ctx_rets
            .as_ref()
            .map(|(r, _)| r.clone())
            .unwrap_or_default();
        let vals = self.infer_list(values, &expected);
        if self.fns.len() == 1 {
            if self.out.ret.is_none() {
                self.out.ret = Some(vals.first());
            }
            return;
        }
        let Some((rets, rets_va)) = ctx_rets else {
            return;
        };
        let n = vals.types.len();
        let multi_last = values.last().is_some_and(|e| e.is_multi());
        if n > rets.len() && !rets_va && !(multi_last && n <= rets.len() + 1 && vals.va) {
            let exp_list: Vec<String> = rets.iter().map(|t| self.show(t)).collect();
            let got_list: Vec<String> = vals.types.iter().map(|t| self.show(t)).collect();
            let msg = format!(
                "in return value: excess return values, expected {} ({}), got {} ({})",
                rets.len(),
                exp_list.join(", "),
                n,
                got_list.join(", ")
            );
            let span = values.get(rets.len()).map(|e| e.span).unwrap_or(s.span);
            self.err(span, msg);
            return;
        }
        for (i, v) in vals.types.iter().enumerate() {
            let exp = if i < rets.len() {
                rets[i].clone()
            } else if rets_va {
                rets.last().cloned().unwrap_or(Type::Unknown)
            } else {
                continue;
            };
            if !self.is_a(v, &exp) {
                let span = values
                    .get(i)
                    .or(values.last())
                    .map(|e| e.span)
                    .unwrap_or(s.span);
                let what = if i == 0 {
                    "in return value".to_string()
                } else {
                    format!("in return value #{}", i + 1)
                };
                let msg = format!("{}: {}", what, self.mismatch(v, &exp));
                self.err(span, msg);
            }
        }
    }

    // =================================================================== narrowing

    fn facts(&self, e: &Expr) -> (Facts, Facts) {
        match &e.kind {
            ExprKind::Paren(inner) => self.facts(inner),
            ExprKind::Is { expr, .. } => {
                if let ExprKind::Name(n) = &expr.unparen().kind {
                    if let (Some(t), Some(slot)) =
                        (self.is_types.get(&e.span.start), self.lookup(&n.text))
                    {
                        let name: Rc<str> = Rc::from(n.text.as_str());
                        let else_t = self.subtract(&slot.ty, t);
                        return (vec![(name.clone(), t.clone())], vec![(name, else_t)]);
                    }
                }
                (Vec::new(), Vec::new())
            }
            ExprKind::Unary {
                op: UnOp::Not,
                expr,
            } => {
                let (a, b) = self.facts(expr);
                (b, a)
            }
            ExprKind::Binary {
                op: BinOp::And,
                lhs,
                rhs,
                ..
            } => {
                let (mut a, la) = self.facts(lhs);
                let (b, lb) = self.facts(rhs);
                a.extend(b);
                // `not (A and B)` = `not A or not B`; with an always-truthy B it is `not A`
                let els = if always_truthy(rhs) {
                    la
                } else {
                    let mut els = Vec::new();
                    for (n, t1) in &la {
                        if let Some((_, t2)) = lb.iter().find(|(m, _)| m == n) {
                            els.push((n.clone(), union_of(vec![t1.clone(), t2.clone()])));
                        }
                    }
                    els
                };
                (a, els)
            }
            ExprKind::Binary {
                op: BinOp::Or,
                lhs,
                rhs,
                ..
            } => {
                let (lt, mut a) = self.facts(lhs);
                let (rt, b) = self.facts(rhs);
                a.extend(b);
                let mut then = Vec::new();
                for (n, t1) in &lt {
                    if let Some((_, t2)) = rt.iter().find(|(m, _)| m == n) {
                        then.push((n.clone(), union_of(vec![t1.clone(), t2.clone()])));
                    }
                }
                (then, a)
            }
            _ => (Vec::new(), Vec::new()),
        }
    }

    fn subtract(&self, cur: &Type, t: &Type) -> Type {
        match cur {
            Type::Union(ms) => {
                let rest: Vec<Type> = ms
                    .iter()
                    .filter(|m| !(self.is_a(m, t) && !m.is_unknownish()))
                    .cloned()
                    .collect();
                if rest.is_empty() {
                    cur.clone()
                } else {
                    union_of(rest)
                }
            }
            _ => cur.clone(),
        }
    }

    fn apply_facts(&mut self, facts: &Facts) {
        for (name, t) in facts {
            if let Some(slot) = self.lookup(name) {
                let narrowed = VarSlot {
                    def: slot.def,
                    ty: t.clone(),
                    is_const: slot.is_const,
                    narrowed: true,
                };
                self.scopes
                    .last_mut()
                    .unwrap()
                    .vars
                    .insert(name.clone(), narrowed);
            }
        }
    }

    // =================================================================== expressions

    fn infer_list(&mut self, es: &[Expr], expected: &[Type]) -> Multi {
        let mut out = Multi {
            types: Vec::new(),
            va: false,
        };
        for (i, e) in es.iter().enumerate() {
            if i + 1 == es.len() && e.is_multi() {
                let m = self.infer_multi(e, expected.get(i..).unwrap_or(&[]));
                out.types.extend(m.types);
                out.va = m.va;
            } else {
                out.types.push(self.infer(e, expected.get(i)));
            }
        }
        out
    }

    fn infer_multi(&mut self, e: &Expr, expected: &[Type]) -> Multi {
        match &e.kind {
            ExprKind::Call {
                callee,
                args,
                args_span,
            } => self.call_expr(e, callee, args, *args_span, expected),
            ExprKind::MethodCall {
                obj,
                name,
                colon,
                args,
                args_span,
            } => {
                let ot = self.infer(obj, None);
                self.out.member_sites.push(MemberSite {
                    dot: *colon,
                    ty: ot.clone(),
                    method: true,
                });
                if name.is_missing() {
                    return Multi::unknown();
                }
                let ft = match self.lookup_member(&ot, &name.text) {
                    Lookup::Found(t, def) => {
                        if let Some(d) = def {
                            self.add_ref(name.span, d, RefKind::Read);
                        }
                        t
                    }
                    Lookup::Missing(rec_like) => {
                        self.index_error(&ot, obj, &name.text, name.span, rec_like);
                        Type::Unknown
                    }
                    Lookup::Lenient => Type::Unknown,
                };
                let self_ty = match &ot {
                    Type::StrLit(_) | Type::Enum(_) => Type::String,
                    t => t.clone(),
                };
                self.apply_call(&ft, args, Some(self_ty), e.span, *args_span)
            }
            ExprKind::Varargs => {
                let va = self.fns.last().and_then(|f| f.varargs.clone());
                match va {
                    Some(t) => Multi {
                        types: vec![t],
                        va: true,
                    },
                    None => {
                        self.err(e.span, "cannot use '...' outside a vararg function");
                        Multi::unknown()
                    }
                }
            }
            ExprKind::Cast { expr, types } => {
                self.infer_multi(expr, &[]);
                let ts: Vec<Type> = types.iter().map(|t| self.resolve_type(t)).collect();
                Multi {
                    types: ts,
                    va: false,
                }
            }
            _ => Multi::one(self.infer(e, expected.first())),
        }
    }

    fn infer(&mut self, e: &Expr, expected: Option<&Type>) -> Type {
        match &e.kind {
            ExprKind::Nil => Type::Nil,
            ExprKind::True | ExprKind::False => Type::Boolean,
            ExprKind::Integer => Type::Integer,
            ExprKind::Float => Type::Number,
            ExprKind::Str(s) => Type::StrLit(Rc::from(s.as_str())),
            ExprKind::Error => Type::Unknown,
            ExprKind::Varargs | ExprKind::Call { .. } | ExprKind::MethodCall { .. } => {
                let exp: Vec<Type> = expected.cloned().into_iter().collect();
                let m = self.infer_multi(e, &exp);
                m.first()
            }
            ExprKind::Cast { expr, types } => {
                self.infer_multi(expr, &[]);
                let ts: Vec<Type> = types.iter().map(|t| self.resolve_type(t)).collect();
                ts.into_iter().next().unwrap_or(Type::Unknown)
            }
            ExprKind::Name(n) => match self.use_var(n, RefKind::Read) {
                Some(slot) => slot.ty,
                None => {
                    self.err(n.span, format!("unknown variable: {}", n.text));
                    Type::Unknown
                }
            },
            ExprKind::Paren(inner) => self.infer(inner, expected),
            ExprKind::Function(f) => self.function_value(f, expected),
            ExprKind::Table(items) => self.table(items, expected),
            ExprKind::Field { obj, name, dot } => {
                let ot = self.infer(obj, None);
                self.out.member_sites.push(MemberSite {
                    dot: *dot,
                    ty: ot.clone(),
                    method: false,
                });
                if name.is_missing() {
                    return Type::Unknown;
                }
                match self.lookup_member(&ot, &name.text) {
                    Lookup::Found(t, def) => {
                        if let Some(d) = def {
                            self.add_ref(name.span, d, RefKind::Read);
                        }
                        t
                    }
                    Lookup::Missing(rec_like) => {
                        self.index_error(&ot, obj, &name.text, name.span, rec_like);
                        Type::Unknown
                    }
                    Lookup::Lenient => Type::Unknown,
                }
            }
            ExprKind::Index { obj, key } => {
                let ot = self.infer(obj, None);
                let kt = self.infer(key, None);
                self.index_type(&ot, &kt, key, obj, false)
            }
            ExprKind::Is { expr, ty } => {
                self.infer(expr, None);
                let t = self.resolve_type(ty);
                self.is_types.insert(e.span.start, t);
                Type::Boolean
            }
            ExprKind::Unary { op, expr } => {
                let t = self.infer(expr, None);
                self.unop(*op, &t, e.span)
            }
            ExprKind::Binary {
                op,
                lhs,
                rhs,
                op_span,
            } => {
                let lt = self.infer(
                    lhs,
                    if matches!(op, BinOp::Or) {
                        expected
                    } else {
                        None
                    },
                );
                let rt = match op {
                    BinOp::And | BinOp::Or => {
                        let (then_f, else_f) = self.facts(lhs);
                        self.push_scope(None, false);
                        self.apply_facts(if matches!(op, BinOp::And) {
                            &then_f
                        } else {
                            &else_f
                        });
                        let rt = self.infer(rhs, expected);
                        self.scopes.pop();
                        rt
                    }
                    _ => self.infer(rhs, None),
                };
                self.binop(*op, &lt, &rt, *op_span)
            }
        }
    }

    fn table(&mut self, items: &[TableItem], expected: Option<&Type>) -> Type {
        let exp = expected.and_then(|t| self.table_target(t));
        match exp {
            Some(Type::Record(rid, args)) if !self.an.store.records[rid as usize].open => {
                let elem = self.an.store.array_elem(rid, &args);
                let has_index = self.an.store.meta(rid, &args, "__index").is_some();
                for (i, item) in items.iter().enumerate() {
                    match item {
                        TableItem::Named { name, ty, value } => {
                            let declared = ty.as_ref().map(|t| self.resolve_type(t));
                            match self.an.store.field(rid, &args, &name.text) {
                                Some((ft, def)) => {
                                    if let Some(d) = def {
                                        self.add_ref(name.span, d, RefKind::Write);
                                    }
                                    let ft = declared.unwrap_or(ft);
                                    let v = self.infer(value, Some(&ft));
                                    if !self.is_a(&v, &ft) {
                                        let msg = format!(
                                            "in record field: {}: {}",
                                            name.text,
                                            self.mismatch(&v, &ft)
                                        );
                                        self.err(value.span, msg);
                                    }
                                }
                                None => {
                                    if !has_index
                                        && !self.an.store.records[rid as usize].is_interface
                                    {
                                        let rname = self.show(&Type::Record(rid, args.clone()));
                                        self.err(
                                            name.span,
                                            format!(
                                                "unknown field {} in record {}",
                                                name.text, rname
                                            ),
                                        );
                                    }
                                    self.infer(value, declared.as_ref());
                                }
                            }
                        }
                        TableItem::Keyed { key, value } => {
                            let kt = self.infer(key, None);
                            let ft = match &kt {
                                Type::StrLit(s) => {
                                    self.an.store.field(rid, &args, s).map(|(t, _)| t)
                                }
                                _ => None,
                            };
                            self.infer(value, ft.as_ref());
                        }
                        TableItem::Positional(v) => {
                            if i + 1 == items.len() && v.is_multi() {
                                let exp: Vec<Type> = elem.clone().into_iter().collect();
                                self.infer_multi(v, &exp);
                                continue;
                            }
                            let t = self.infer(v, elem.as_ref());
                            if let Some(el) = &elem {
                                if !self.is_a(&t, el) {
                                    let msg =
                                        format!("in array element: {}", self.mismatch(&t, el));
                                    self.err(v.span, msg);
                                }
                            }
                        }
                    }
                }
                Type::Record(rid, args)
            }
            Some(Type::Array(el)) => {
                for (i, item) in items.iter().enumerate() {
                    match item {
                        TableItem::Positional(v) => {
                            if i + 1 == items.len() && v.is_multi() {
                                let m = self.infer_multi(v, &[(*el).clone()]);
                                for t in &m.types {
                                    if !self.is_a(t, &el) {
                                        let msg =
                                            format!("in array element: {}", self.mismatch(t, &el));
                                        self.err(v.span, msg);
                                        break;
                                    }
                                }
                                continue;
                            }
                            let t = self.infer(v, Some(&el));
                            if !self.is_a(&t, &el) {
                                let msg = format!("in array element: {}", self.mismatch(&t, &el));
                                self.err(v.span, msg);
                            }
                        }
                        TableItem::Keyed { key, value } => {
                            self.infer(key, None);
                            self.infer(value, Some(&el));
                        }
                        TableItem::Named { value, .. } => {
                            self.infer(value, None);
                        }
                    }
                }
                Type::Array(el)
            }
            Some(Type::Map(k, v)) => {
                for item in items {
                    match item {
                        TableItem::Named { name, value, .. } => {
                            let vt = self.infer(value, Some(&v));
                            if !self.is_a(&Type::StrLit(Rc::from(name.text.as_str())), &k) {
                                let msg = format!(
                                    "in map key: {}",
                                    self.mismatch(&Type::StrLit(Rc::from(name.text.as_str())), &k)
                                );
                                self.err(name.span, msg);
                            } else if !self.is_a(&vt, &v) {
                                let msg = format!("in map value: {}", self.mismatch(&vt, &v));
                                self.err(value.span, msg);
                            }
                        }
                        TableItem::Keyed { key, value } => {
                            let kt = self.infer(key, Some(&k));
                            let vt = self.infer(value, Some(&v));
                            if !self.is_a(&kt, &k) {
                                let msg = format!("in map key: {}", self.mismatch(&kt, &k));
                                self.err(key.span, msg);
                            } else if !self.is_a(&vt, &v) {
                                let msg = format!("in map value: {}", self.mismatch(&vt, &v));
                                self.err(value.span, msg);
                            }
                        }
                        TableItem::Positional(e) => {
                            self.infer(e, Some(&v));
                        }
                    }
                }
                Type::Map(k, v)
            }
            Some(Type::Tuple(ts)) => {
                let mut idx = 0;
                for item in items {
                    match item {
                        TableItem::Positional(e) => {
                            let exp = ts.get(idx).cloned();
                            let t = self.infer(e, exp.as_ref());
                            if let Some(x) = &exp {
                                if !self.is_a(&t, x) {
                                    let msg = format!(
                                        "in tuple element {}: {}",
                                        idx + 1,
                                        self.mismatch(&t, x)
                                    );
                                    self.err(e.span, msg);
                                }
                            }
                            idx += 1;
                        }
                        TableItem::Named { value, .. } => {
                            self.infer(value, None);
                        }
                        TableItem::Keyed { key, value } => {
                            self.infer(key, None);
                            self.infer(value, None);
                        }
                    }
                }
                Type::Tuple(ts)
            }
            _ => self.table_untyped(items),
        }
    }

    /// Picks the table-like member of an expected type.
    fn table_target(&self, t: &Type) -> Option<Type> {
        match t {
            Type::Record(..) | Type::Array(_) | Type::Map(..) | Type::Tuple(_) => Some(t.clone()),
            Type::Union(ts) => {
                let tables: Vec<&Type> = ts
                    .iter()
                    .filter(|t| {
                        matches!(
                            t,
                            Type::Record(..) | Type::Array(_) | Type::Map(..) | Type::Tuple(_)
                        )
                    })
                    .collect();
                if tables.len() == 1 {
                    Some(tables[0].clone())
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn table_untyped(&mut self, items: &[TableItem]) -> Type {
        let mut lit = TableLit::default();
        for (i, item) in items.iter().enumerate() {
            match item {
                TableItem::Positional(v) => {
                    if i + 1 == items.len() && v.is_multi() {
                        let m = self.infer_multi(v, &[]);
                        if m.va {
                            lit.array.push(m.first());
                        } else {
                            lit.array.extend(m.types);
                        }
                    } else {
                        lit.array.push(self.infer(v, None));
                    }
                }
                TableItem::Named { name, ty, value } => {
                    let declared = ty.as_ref().map(|t| self.resolve_type(t));
                    let v = self.infer(value, declared.as_ref());
                    lit.fields
                        .push((Rc::from(name.text.as_str()), declared.unwrap_or(v)));
                }
                TableItem::Keyed { key, value } => {
                    let k = self.infer(key, None);
                    let v = self.infer(value, None);
                    match k {
                        Type::StrLit(name) => lit.fields.push((name, v)),
                        k => lit.keyed.push((widen(&k), widen(&v))),
                    }
                }
            }
        }
        if lit.fields.is_empty() && lit.keyed.is_empty() && !lit.array.is_empty() {
            let elems: Vec<Type> = lit.array.iter().map(widen).collect();
            let all_num = elems
                .iter()
                .all(|t| matches!(t, Type::Integer | Type::Number));
            let el = if all_num && elems.iter().any(|t| matches!(t, Type::Number)) {
                Type::Number
            } else {
                union_of(elems)
            };
            return Type::Array(Rc::new(el));
        }
        if lit.fields.is_empty() && lit.array.is_empty() && !lit.keyed.is_empty() {
            let k = union_of(lit.keyed.iter().map(|(k, _)| k.clone()).collect());
            let v = union_of(lit.keyed.iter().map(|(_, v)| v.clone()).collect());
            return Type::Map(Rc::new(k), Rc::new(v));
        }
        Type::TableLit(Rc::new(lit))
    }

    fn lookup_member(&self, t: &Type, name: &str) -> Lookup {
        match t {
            Type::Record(r, args) => self.record_member(*r, args, name),
            Type::TypeDecl(inner) => match &**inner {
                Type::Record(r, args) => self.record_member(*r, args, name),
                _ => Lookup::Lenient,
            },
            Type::String | Type::StrLit(_) | Type::Enum(_) => match self.an.string_rec {
                Some(r) => match self.an.store.field(r, &[], name) {
                    Some((t, d)) => Lookup::Found(t, d),
                    None => Lookup::Missing(true),
                },
                None => Lookup::Lenient,
            },
            Type::Map(k, v) => {
                if self.is_a(&Type::String, k) {
                    Lookup::Found((**v).clone(), None)
                } else {
                    Lookup::Lenient
                }
            }
            Type::TableLit(lit) => match lit.fields.iter().find(|(n, _)| n.as_ref() == name) {
                Some((_, t)) => Lookup::Found(t.clone(), None),
                None => Lookup::Lenient,
            },
            Type::Union(ts) => {
                let mut found = Vec::new();
                let mut def = None;
                let mut missing = false;
                for m in ts.iter() {
                    if matches!(m, Type::Nil) {
                        continue;
                    }
                    match self.lookup_member(m, name) {
                        Lookup::Found(t, d) => {
                            found.push(t);
                            def = def.or(d);
                        }
                        Lookup::Missing(_) => missing = true,
                        Lookup::Lenient => return Lookup::Lenient,
                    }
                }
                if found.is_empty() && missing {
                    Lookup::Missing(false)
                } else if found.is_empty() {
                    Lookup::Lenient
                } else {
                    Lookup::Found(union_of(found), def)
                }
            }
            Type::Integer
            | Type::Number
            | Type::Boolean
            | Type::Array(_)
            | Type::Tuple(_)
            | Type::Function(_) => Lookup::Missing(false),
            _ => Lookup::Lenient,
        }
    }

    fn record_member(&self, r: RecId, args: &[Type], name: &str) -> Lookup {
        match self.an.store.field(r, args, name) {
            Some((t, d)) => Lookup::Found(t, d),
            None => {
                let info = &self.an.store.records[r as usize];
                if info.open || self.an.store.meta(r, args, "__index").is_some() {
                    Lookup::Lenient
                } else {
                    Lookup::Missing(true)
                }
            }
        }
    }

    fn index_error(&mut self, t: &Type, obj: &Expr, key: &str, span: Span, rec_like: bool) {
        let var = match &obj.unparen().kind {
            ExprKind::Name(n) => Some(n.text.clone()),
            _ => None,
        };
        let shown = match t {
            Type::TypeDecl(inner) => self.show(inner),
            other => self.show(other),
        };
        let is_iface = match t {
            Type::Record(r, _) => self.an.store.records[*r as usize].is_interface,
            _ => false,
        };
        let msg = match (rec_like, var, is_iface) {
            (true, Some(v), true) => {
                format!("invalid key '{key}' in '{v}' of interface type {shown}")
            }
            (true, Some(v), false) => {
                format!("invalid key '{key}' in record '{v}' of type {shown}")
            }
            (true, None, _) => format!("invalid key '{key}' in type {shown}"),
            (false, Some(v), _) => {
                format!("cannot index key '{key}' in variable '{v}' of type {shown}")
            }
            (false, None, _) => format!("cannot index key '{key}' in type {shown}"),
        };
        self.err(span, msg);
    }

    fn index_type(&mut self, ot: &Type, kt: &Type, key: &Expr, obj: &Expr, _write: bool) -> Type {
        match ot {
            Type::Array(e) => (**e).clone(),
            Type::Map(_, v) => (**v).clone(),
            Type::Tuple(ts) => {
                let n = if matches!(key.kind, ExprKind::Integer) {
                    self.text(key.span).parse::<usize>().ok()
                } else {
                    None
                };
                match n {
                    Some(n) if n >= 1 && n <= ts.len() => ts[n - 1].clone(),
                    Some(_) => Type::Nil,
                    None => union_of(ts.to_vec()),
                }
            }
            Type::Record(r, args) => match kt {
                Type::StrLit(s) => match self.lookup_member(ot, s) {
                    Lookup::Found(t, d) => {
                        if let Some(d) = d {
                            self.add_ref(key.span, d, RefKind::Read);
                        }
                        t
                    }
                    Lookup::Missing(rl) => {
                        self.index_error(ot, obj, s, key.span, rl);
                        Type::Unknown
                    }
                    Lookup::Lenient => Type::Unknown,
                },
                Type::Integer | Type::Number => {
                    self.an.store.array_elem(*r, args).unwrap_or(Type::Unknown)
                }
                _ => Type::Unknown,
            },
            Type::TableLit(lit) => match kt {
                Type::StrLit(s) => lit
                    .fields
                    .iter()
                    .find(|(n, _)| n == s)
                    .map(|(_, t)| t.clone())
                    .unwrap_or(Type::Unknown),
                _ => Type::Unknown,
            },
            _ => Type::Unknown,
        }
    }

    // =================================================================== calls

    fn call_expr(
        &mut self,
        e: &Expr,
        callee: &Expr,
        args: &[Expr],
        args_span: Span,
        _expected: &[Type],
    ) -> Multi {
        // special functions from the standard library
        if let ExprKind::Name(n) = &callee.kind {
            if let Some(slot) = self.lookup(&n.text) {
                if self.is_builtin_def(slot.def) {
                    match n.text.as_str() {
                        "require" => {
                            self.add_ref(n.span, slot.def, RefKind::Read);
                            self.out.call_sites.push(CallSite {
                                args_span,
                                args: args.iter().map(|a| a.span).collect(),
                                callee: slot.ty.clone(),
                                method: false,
                            });
                            if let [arg] = args {
                                if let ExprKind::Str(name) = &arg.kind {
                                    return Multi::one(self.require_module(name, arg.span));
                                }
                            }
                            for a in args {
                                self.infer(a, None);
                            }
                            return Multi::one(Type::Unknown);
                        }
                        "pcall" | "xpcall" if !args.is_empty() => {
                            self.add_ref(n.span, slot.def, RefKind::Read);
                            self.out.call_sites.push(CallSite {
                                args_span,
                                args: args.iter().map(|a| a.span).collect(),
                                callee: slot.ty.clone(),
                                method: false,
                            });
                            let ft = self.infer(&args[0], None);
                            for a in &args[1..] {
                                self.infer_multi(a, &[]);
                            }
                            let mut types = vec![Type::Boolean];
                            return match ft {
                                Type::Function(f) if f.type_params.is_empty() => {
                                    types.extend(f.rets.iter().cloned());
                                    if f.rets.is_empty() {
                                        types.push(Type::Unknown);
                                    }
                                    Multi {
                                        types,
                                        va: f.rets_va || f.rets.is_empty(),
                                    }
                                }
                                _ => {
                                    types.push(Type::Unknown);
                                    Multi { types, va: true }
                                }
                            };
                        }
                        _ => {}
                    }
                }
            }
        }
        let ct = self.infer(callee, None);
        self.apply_call(&ct, args, None, e.span, args_span)
    }

    fn require_module(&mut self, name: &str, span: Span) -> Type {
        let path = self.host.resolve_module(name, &self.path);
        self.out.requires.push(RequireSite {
            span,
            name: name.to_string(),
            path: path.clone(),
        });
        match path {
            Some(p) => match self.an.load(self.host, &p) {
                Some(id) => {
                    let m = &self.an.modules[id as usize];
                    if m.done {
                        m.ret.clone()
                    } else {
                        Type::Unknown // circular require
                    }
                }
                None => Type::Unknown,
            },
            None => {
                self.hint(
                    span,
                    format!("module not found: '{name}' (types from it are unknown)"),
                );
                Type::Unknown
            }
        }
    }

    fn apply_call(
        &mut self,
        ft: &Type,
        args: &[Expr],
        self_arg: Option<Type>,
        call_span: Span,
        args_span: Span,
    ) -> Multi {
        let site = self.out.call_sites.len();
        self.out.call_sites.push(CallSite {
            args_span,
            args: args.iter().map(|a| a.span).collect(),
            callee: ft.clone(),
            method: self_arg.is_some(),
        });
        let result = match ft {
            Type::Function(f) => self.call_fn(f, args, self_arg, args_span),
            Type::Poly(fs) => self.call_poly(fs, args, self_arg, args_span),
            Type::TypeDecl(inner) => match &**inner {
                Type::Record(r, a) => {
                    self.call_meta(*r, a, Type::Record(*r, a.clone()), args, call_span, site)
                }
                _ => {
                    self.infer_args_plain(args);
                    Multi::unknown()
                }
            },
            Type::Record(r, a) => {
                if self.an.store.records[*r as usize].open {
                    self.infer_args_plain(args);
                    Multi::unknown()
                } else {
                    self.call_meta(*r, a, ft.clone(), args, call_span, site)
                }
            }
            Type::Boolean
            | Type::Integer
            | Type::Number
            | Type::String
            | Type::StrLit(_)
            | Type::Enum(_)
            | Type::Array(_)
            | Type::Map(..)
            | Type::Tuple(_)
            | Type::TableLit(_) => {
                let msg = format!("not a function: {}", self.show(ft));
                self.err(call_span, msg);
                self.infer_args_plain(args);
                Multi::unknown()
            }
            _ => {
                self.infer_args_plain(args);
                Multi::unknown()
            }
        };
        result
    }

    fn call_meta(
        &mut self,
        r: RecId,
        a: &[Type],
        self_ty: Type,
        args: &[Expr],
        call_span: Span,
        site: usize,
    ) -> Multi {
        match self.an.store.meta(r, a, "__call") {
            Some(Type::Function(f)) => {
                self.out.call_sites[site].callee = Type::Function(f.clone());
                self.out.call_sites[site].method = true;
                self.call_fn(&f, args, Some(self_ty), call_span)
            }
            Some(Type::Poly(fs)) => self.call_poly(&fs, args, Some(self_ty), call_span),
            Some(_) => {
                self.infer_args_plain(args);
                Multi::unknown()
            }
            None => {
                let msg = format!("not a function: {}", self.show(&self_ty));
                self.err(call_span, msg);
                self.infer_args_plain(args);
                Multi::unknown()
            }
        }
    }

    fn infer_args_plain(&mut self, args: &[Expr]) -> (Vec<Type>, Option<Multi>) {
        let mut types = Vec::new();
        let mut extra = None;
        for (i, a) in args.iter().enumerate() {
            if i + 1 == args.len() && a.is_multi() {
                let m = self.infer_multi(a, &[]);
                types.push(m.first());
                extra = Some(m);
            } else {
                types.push(self.infer(a, None));
            }
        }
        (types, extra)
    }

    fn effective_params(f: &FnType, has_self: bool) -> Vec<Param> {
        let mut params = f.params.clone();
        if has_self && !params.is_empty() {
            params.remove(0);
        }
        params
    }

    fn arity_text(min: usize, max: usize, va: bool) -> String {
        if min < max {
            if min > 0 {
                if va {
                    format!("at least {min}")
                } else {
                    format!("at least {min} and at most {max}")
                }
            } else if va {
                "any number".to_string()
            } else {
                format!("at most {max}")
            }
        } else if va && min == max {
            format!("at least {min}")
        } else {
            max.to_string()
        }
    }

    fn min_arity(params: &[Param]) -> usize {
        params
            .iter()
            .rposition(|p| !p.opt)
            .map(|i| i + 1)
            .unwrap_or(0)
    }

    fn call_fn(
        &mut self,
        f: &FnType,
        args: &[Expr],
        self_arg: Option<Type>,
        call_span: Span,
    ) -> Multi {
        let has_self = self_arg.is_some();
        let params = Self::effective_params(f, has_self);
        let tvs: Vec<u32> = f.type_params.iter().map(|p| p.id).collect();
        let generic = !tvs.is_empty();
        let mut s = Subst::new();
        if let (Some(st), true, Some(p0)) = (&self_arg, generic, f.params.first()) {
            self.an.store.bind(&p0.ty, st, &mut s, &tvs);
        }
        let param_ty = |i: usize| -> Option<Type> {
            params
                .get(i)
                .map(|p| p.ty.clone())
                .or_else(|| f.varargs.clone())
        };
        let n = args.len();
        let mut arg_types: Vec<Type> = vec![Type::Unknown; n];
        let mut extra: Option<Multi> = None;
        let mut deferred = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let pt = param_ty(i);
            if generic && matches!(a.unparen().kind, ExprKind::Function(_) | ExprKind::Table(_)) {
                deferred.push(i);
                continue;
            }
            let exp = pt.as_ref().map(|t| subst(t, &s));
            if i + 1 == n && a.is_multi() {
                let mut exps: Vec<Type> = Vec::new();
                for j in i..i + 8 {
                    match param_ty(j) {
                        Some(t) => exps.push(subst(&t, &s)),
                        None => break,
                    }
                }
                let m = self.infer_multi(a, &exps);
                arg_types[i] = m.first();
                for (j, t) in m.types.iter().enumerate() {
                    if let Some(p) = param_ty(i + j) {
                        self.an.store.bind(&p, t, &mut s, &tvs);
                    }
                }
                extra = Some(m);
            } else {
                arg_types[i] = self.infer(a, exp.as_ref());
                if let Some(p) = &pt {
                    self.an.store.bind(p, &arg_types[i], &mut s, &tvs);
                }
            }
        }
        for i in deferred {
            let pt = param_ty(i);
            let exp = pt.as_ref().map(|t| subst(t, &s));
            arg_types[i] = self.infer(&args[i], exp.as_ref());
            if let Some(p) = &pt {
                self.an.store.bind(p, &arg_types[i], &mut s, &tvs);
            }
        }
        // argument types
        for (i, at) in arg_types.iter().enumerate() {
            let Some(pt) = param_ty(i) else { continue };
            let pt = erase_vars(&subst(&pt, &s), &tvs);
            if !self.is_a(at, &pt) {
                let msg = format!("argument {}: {}", i + 1, self.mismatch(at, &pt));
                self.err(args[i].span, msg);
            }
        }
        if let Some(m) = &extra {
            for (j, t) in m.types.iter().enumerate().skip(1) {
                let Some(pt) = param_ty(n - 1 + j) else { break };
                let pt = erase_vars(&subst(&pt, &s), &tvs);
                if !self.is_a(t, &pt) {
                    let msg = format!("argument {}: {}", n + j, self.mismatch(t, &pt));
                    self.err(args[n - 1].span, msg);
                }
            }
        }
        // arity
        if self.arity {
            let extra_known = extra
                .as_ref()
                .map(|m| m.types.len().saturating_sub(1))
                .unwrap_or(0);
            let unknown_count = extra.as_ref().is_some_and(|m| m.va);
            let given = n + extra_known;
            let min = Self::min_arity(&params);
            let max = params.len();
            let va = f.varargs.is_some();
            let too_few = given < min && !unknown_count;
            let too_many = !va && (if unknown_count { n > max } else { given > max });
            if too_few || too_many {
                let msg = format!(
                    "wrong number of arguments (given {}, expects {})",
                    given,
                    Self::arity_text(min, max, va)
                );
                self.err(call_span, msg);
            }
        }
        let rets = f
            .rets
            .iter()
            .map(|t| erase_vars(&subst(t, &s), &tvs))
            .collect();
        Multi {
            types: rets,
            va: f.rets_va,
        }
    }

    fn call_poly(
        &mut self,
        fs: &[Type],
        args: &[Expr],
        self_arg: Option<Type>,
        call_span: Span,
    ) -> Multi {
        let has_self = self_arg.is_some();
        let (types, extra) = self.infer_args_plain(args);
        let n = args.len();
        let extra_known = extra
            .as_ref()
            .map(|m| m.types.len().saturating_sub(1))
            .unwrap_or(0);
        let unknown_count = extra.as_ref().is_some_and(|m| m.va);
        let given = n + extra_known;
        let mut all_types = types.clone();
        if let Some(m) = &extra {
            all_types.extend(m.types.iter().skip(1).cloned());
        }
        let fns: Vec<Rc<FnType>> = fs
            .iter()
            .filter_map(|t| match t {
                Type::Function(f) => Some(f.clone()),
                _ => None,
            })
            .collect();
        let arity_ok = |f: &FnType| {
            let params = Self::effective_params(f, has_self);
            let min = Self::min_arity(&params);
            let max = params.len();
            (given >= min || unknown_count)
                && (f.varargs.is_some() || given <= max || unknown_count)
        };
        let types_ok = |c: &Self, f: &FnType| {
            let params = Self::effective_params(f, has_self);
            all_types.iter().enumerate().all(|(i, t)| {
                match params.get(i).map(|p| &p.ty).or(f.varargs.as_ref()) {
                    Some(pt) => c.is_a(
                        t,
                        &erase_vars(pt, &f.type_params.iter().map(|p| p.id).collect::<Vec<_>>()),
                    ),
                    None => true,
                }
            })
        };
        let chosen = fns
            .iter()
            .find(|f| arity_ok(f) && types_ok(self, f))
            .or_else(|| fns.iter().find(|f| arity_ok(f)))
            .cloned();
        let Some(f) = chosen else {
            if self.arity && !fns.is_empty() {
                let mut expects: Vec<String> = fns
                    .iter()
                    .map(|f| {
                        let p = Self::effective_params(f, has_self);
                        Self::arity_text(Self::min_arity(&p), p.len(), f.varargs.is_some())
                    })
                    .collect();
                expects.sort();
                expects.dedup();
                let msg = format!(
                    "wrong number of arguments (given {}, expects {})",
                    given,
                    expects.join(" or ")
                );
                self.err(call_span, msg);
            }
            return match fns.first() {
                Some(f) => Multi {
                    types: f
                        .rets
                        .iter()
                        .map(|t| {
                            erase_vars(t, &f.type_params.iter().map(|p| p.id).collect::<Vec<_>>())
                        })
                        .collect(),
                    va: f.rets_va,
                },
                None => Multi::unknown(),
            };
        };
        let tvs: Vec<u32> = f.type_params.iter().map(|p| p.id).collect();
        let params = Self::effective_params(&f, has_self);
        let mut s = Subst::new();
        if let (Some(st), Some(p0)) = (&self_arg, f.params.first()) {
            self.an.store.bind(&p0.ty, st, &mut s, &tvs);
        }
        for (i, t) in all_types.iter().enumerate() {
            if let Some(pt) = params.get(i).map(|p| &p.ty).or(f.varargs.as_ref()) {
                self.an.store.bind(pt, t, &mut s, &tvs);
            }
        }
        Multi {
            types: f
                .rets
                .iter()
                .map(|t| erase_vars(&subst(t, &s), &tvs))
                .collect(),
            va: f.rets_va,
        }
    }

    // =================================================================== operators

    fn numeric(t: &Type) -> bool {
        matches!(t, Type::Integer | Type::Number)
    }

    fn definitely_not_numeric(t: &Type) -> bool {
        matches!(
            t,
            Type::Boolean
                | Type::String
                | Type::StrLit(_)
                | Type::Enum(_)
                | Type::Array(_)
                | Type::Map(..)
                | Type::Tuple(_)
                | Type::Function(_)
                | Type::TableLit(_)
                | Type::Thread
        )
    }

    fn meta_result(&self, t: &Type, name: &str) -> Option<Type> {
        let (r, a) = match t {
            Type::Record(r, a) => (*r, a.clone()),
            _ => return None,
        };
        match self.an.store.meta(r, &a, name)? {
            Type::Function(f) => Some(f.rets.first().cloned().unwrap_or(Type::Unknown)),
            _ => Some(Type::Unknown),
        }
    }

    fn binop(&mut self, op: BinOp, l: &Type, r: &Type, span: Span) -> Type {
        use BinOp::*;
        match op {
            And => r.clone(),
            Or => {
                if l.is_unknownish() || r.is_unknownish() {
                    Type::Unknown
                } else if matches!(l, Type::Nil) {
                    r.clone()
                } else if self.is_a(r, l) {
                    l.clone()
                } else if self.is_a(l, r) {
                    r.clone()
                } else {
                    union_of(vec![l.clone(), r.clone()])
                }
            }
            Eq | Ne | Lt | Gt | Le | Ge => Type::Boolean,
            Concat => {
                if let Some(t) = self
                    .meta_result(l, "__concat")
                    .or_else(|| self.meta_result(r, "__concat"))
                {
                    return t;
                }
                let bad = |t: &Type| {
                    matches!(
                        t,
                        Type::Boolean
                            | Type::Array(_)
                            | Type::Map(..)
                            | Type::Tuple(_)
                            | Type::Function(_)
                            | Type::TableLit(_)
                    )
                };
                if bad(l) || bad(r) {
                    let msg = format!(
                        "cannot use operator '..' for types {} and {}",
                        self.show(l),
                        self.show(r)
                    );
                    self.err(span, msg);
                }
                Type::String
            }
            Add | Sub | Mul | Div | IDiv | Mod | Pow => {
                if Self::numeric(l) && Self::numeric(r) {
                    return match op {
                        Div | Pow => Type::Number,
                        _ if matches!((l, r), (Type::Integer, Type::Integer)) => Type::Integer,
                        _ => Type::Number,
                    };
                }
                let mm = op.metamethod().unwrap_or("");
                if let Some(t) = self.meta_result(l, mm).or_else(|| self.meta_result(r, mm)) {
                    return t;
                }
                if Self::definitely_not_numeric(l) || Self::definitely_not_numeric(r) {
                    let msg = format!(
                        "cannot use operator '{}' for types {} and {}",
                        op.as_str(),
                        self.show(&widen(l)),
                        self.show(&widen(r))
                    );
                    self.err(span, msg);
                }
                if matches!(op, Div | Pow) && (Self::numeric(l) || Self::numeric(r)) {
                    Type::Number
                } else {
                    Type::Unknown
                }
            }
            BAnd | BOr | BXor | Shl | Shr => {
                let mm = op.metamethod().unwrap_or("");
                if let Some(t) = self.meta_result(l, mm).or_else(|| self.meta_result(r, mm)) {
                    return t;
                }
                Type::Integer
            }
        }
    }

    fn unop(&mut self, op: UnOp, t: &Type, span: Span) -> Type {
        match op {
            UnOp::Not => Type::Boolean,
            UnOp::Len => match t {
                Type::Record(r, a) => {
                    let info = &self.an.store.records[*r as usize];
                    if info.open || info.array_elem.is_some() {
                        Type::Integer
                    } else if let Some(t) = self.meta_result(t, "__len") {
                        t
                    } else {
                        let _ = a;
                        let msg = format!("cannot use operator '#' on type {}", self.show(t));
                        self.err(span, msg);
                        Type::Integer
                    }
                }
                Type::Boolean | Type::Integer | Type::Number | Type::Function(_) => {
                    let msg = format!("cannot use operator '#' on type {}", self.show(t));
                    self.err(span, msg);
                    Type::Integer
                }
                _ => Type::Integer,
            },
            UnOp::Neg => match t {
                Type::Integer => Type::Integer,
                Type::Number => Type::Number,
                Type::Record(..) => self.meta_result(t, "__unm").unwrap_or(Type::Unknown),
                _ => Type::Unknown,
            },
            UnOp::BNot => match t {
                Type::Record(..) => self.meta_result(t, "__bnot").unwrap_or(Type::Integer),
                _ => Type::Integer,
            },
        }
    }
}

fn always_truthy(e: &Expr) -> bool {
    matches!(
        &e.unparen().kind,
        ExprKind::True
            | ExprKind::Integer
            | ExprKind::Float
            | ExprKind::Str(_)
            | ExprKind::Table(_)
            | ExprKind::Function(_)
    )
}

/// Whether control never falls through the end of the block.
fn block_exits(b: &Block) -> bool {
    match b.stmts.last().map(|s| &s.kind) {
        Some(StmtKind::Return(_)) | Some(StmtKind::Break) | Some(StmtKind::Goto(_)) => true,
        Some(StmtKind::Expr(e)) => match &e.kind {
            ExprKind::Call { callee, .. } => {
                matches!(&callee.kind, ExprKind::Name(n) if n.text == "error")
            }
            _ => false,
        },
        _ => false,
    }
}

/// Names of the type declarations in `stmts` that must be resolved in program
/// order rather than hoisted: those that refer to a value declared by a
/// statement of the same block (`local ffi = require("ffi")` followed by
/// `local type CData = ffi.CData`), directly or through another such type.
fn late_type_names(stmts: &[Stmt]) -> HashSet<&str> {
    let mut values: HashSet<&str> = HashSet::new();
    let mut types: Vec<(&str, Vec<&str>)> = Vec::new();
    for stmt in stmts {
        match &stmt.kind {
            StmtKind::Local { names, .. } | StmtKind::Global { names, .. } => {
                values.extend(names.iter().map(|n| n.name.text.as_str()));
            }
            StmtKind::LocalFunction { name, .. } => {
                values.insert(name.text.as_str());
            }
            StmtKind::TypeDecl { name, def, .. } if !name.is_missing() => {
                let mut refs = Vec::new();
                typedef_refs(def, &mut refs);
                types.push((name.text.as_str(), refs));
            }
            _ => {}
        }
    }
    let mut late: HashSet<&str> = HashSet::new();
    if values.is_empty() || types.is_empty() {
        return late;
    }
    for (n, _) in &types {
        values.remove(n);
    }
    loop {
        let mut changed = false;
        for (n, refs) in &types {
            if !late.contains(n) && refs.iter().any(|r| values.contains(r) || late.contains(r)) {
                late.insert(n);
                changed = true;
            }
        }
        if !changed {
            return late;
        }
    }
}

/// First names of the nominal types a type definition refers to.
fn typedef_refs<'a>(def: &'a TypeDef, out: &mut Vec<&'a str>) {
    match def {
        TypeDef::Record(body) => {
            if let Some(t) = &body.array_elem {
                type_refs(t, out);
            }
            for t in &body.interfaces {
                type_refs(t, out);
            }
            for e in &body.entries {
                match e {
                    RecordEntry::Field { ty, .. } => type_refs(ty, out),
                    RecordEntry::Nested {
                        type_params, def, ..
                    } => {
                        for tp in type_params {
                            if let Some(c) = &tp.constraint {
                                type_refs(c, out);
                            }
                        }
                        typedef_refs(def, out);
                    }
                }
            }
        }
        TypeDef::Alias(t) => type_refs(t, out),
        TypeDef::Enum(_) | TypeDef::Require(_) => {}
    }
}

fn type_refs<'a>(t: &'a TypeExpr, out: &mut Vec<&'a str>) {
    match &t.kind {
        TypeExprKind::Nominal { names, args } => {
            if let Some(n) = names.first() {
                out.push(n.text.as_str());
            }
            for a in args {
                type_refs(a, out);
            }
        }
        TypeExprKind::Array(e) => type_refs(e, out),
        TypeExprKind::Map(k, v) => {
            type_refs(k, out);
            type_refs(v, out);
        }
        TypeExprKind::Tuple(ts) | TypeExprKind::Union(ts) => {
            for t in ts {
                type_refs(t, out);
            }
        }
        TypeExprKind::Function(f) => {
            for tp in &f.type_params {
                if let Some(c) = &tp.constraint {
                    type_refs(c, out);
                }
            }
            for p in &f.params {
                type_refs(&p.ty, out);
            }
            if let Some(v) = &f.varargs {
                type_refs(v, out);
            }
            for r in &f.rets.types {
                type_refs(r, out);
            }
        }
        TypeExprKind::Nil | TypeExprKind::Error => {}
    }
}
