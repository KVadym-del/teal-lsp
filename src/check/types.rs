//! Type representation and the per-analysis type store.

use std::collections::HashMap;
use std::rc::Rc;

pub type DefId = u32;
pub type ModId = u32;
pub type RecId = u32;

#[derive(Clone, Debug)]
pub enum Type {
    /// Unknown / error type: compatible with everything, never reported.
    Unknown,
    Any,
    Nil,
    Boolean,
    Integer,
    Number,
    String,
    Thread,
    Userdata,
    /// A string literal (so it can be checked against enums).
    StrLit(Rc<str>),
    Function(Rc<FnType>),
    /// Overloaded function.
    Poly(Rc<[Type]>),
    Array(Rc<Type>),
    Map(Rc<Type>, Rc<Type>),
    Tuple(Rc<[Type]>),
    Record(RecId, Rc<[Type]>),
    Enum(u32),
    Union(Rc<[Type]>),
    TypeVar(u32, Rc<str>),
    /// A type used as a value (e.g. the name of a record).
    TypeDecl(Rc<Type>),
    /// A generic type alias awaiting type arguments.
    GenericAlias(u32),
    /// Type of a table constructor that was not checked against an expected type.
    TableLit(Rc<TableLit>),
}

#[derive(Clone, Debug, Default)]
pub struct FnType {
    pub type_params: Vec<TypeParam>,
    pub params: Vec<Param>,
    pub varargs: Option<Type>,
    pub rets: Vec<Type>,
    pub rets_va: bool,
    pub is_method: bool,
}

impl FnType {
    pub fn min_arity(&self) -> usize {
        // number of params up to and including the last non-optional one
        self.params
            .iter()
            .rposition(|p| !p.opt)
            .map(|i| i + 1)
            .unwrap_or(0)
    }
}

#[derive(Clone, Debug)]
pub struct Param {
    pub name: Option<Rc<str>>,
    pub ty: Type,
    pub opt: bool,
}

#[derive(Clone, Debug)]
pub struct TypeParam {
    pub name: Rc<str>,
    pub id: u32,
}

#[derive(Clone, Debug, Default)]
pub struct TableLit {
    pub fields: Vec<(Rc<str>, Type)>,
    pub array: Vec<Type>,
    pub keyed: Vec<(Type, Type)>,
}

#[derive(Clone, Debug)]
pub struct FieldInfo {
    pub name: Rc<str>,
    pub ty: Type,
    pub def: Option<DefId>,
}

#[derive(Clone, Debug, Default)]
pub struct RecordInfo {
    pub name: Rc<str>,
    pub is_interface: bool,
    /// Inferred from `local t = {}`: unknown keys are allowed and fields are added on assignment.
    pub open: bool,
    pub type_params: Vec<TypeParam>,
    pub fields: Vec<FieldInfo>,
    pub index: HashMap<Rc<str>, usize>,
    pub meta: HashMap<Rc<str>, Type>,
    pub array_elem: Option<Type>,
    pub interfaces: Vec<Type>,
    pub is_userdata: bool,
    pub def: Option<DefId>,
}

#[derive(Clone, Debug)]
pub struct EnumInfo {
    pub name: Rc<str>,
    pub members: Vec<Rc<str>>,
    pub def: Option<DefId>,
}

#[derive(Clone, Debug)]
pub struct AliasInfo {
    pub name: Rc<str>,
    pub params: Vec<TypeParam>,
    pub body: Type,
}

#[derive(Default)]
pub struct TypeStore {
    pub records: Vec<RecordInfo>,
    pub enums: Vec<EnumInfo>,
    pub aliases: Vec<AliasInfo>,
    next_tv: u32,
}

pub type Subst = HashMap<u32, Type>;

impl TypeStore {
    pub fn new_tv(&mut self) -> u32 {
        self.next_tv += 1;
        self.next_tv
    }

    pub fn new_record(&mut self, info: RecordInfo) -> RecId {
        self.records.push(info);
        (self.records.len() - 1) as RecId
    }

    pub fn add_field(&mut self, rec: RecId, name: Rc<str>, ty: Type, def: Option<DefId>) -> bool {
        let r = &mut self.records[rec as usize];
        if let Some(&i) = r.index.get(&name) {
            // overloads: functions declared twice form a poly type
            let old = r.fields[i].ty.clone();
            match (&old, &ty) {
                (Type::Function(_), Type::Function(_)) => {
                    r.fields[i].ty = Type::Poly(Rc::from(vec![old, ty]));
                    true
                }
                (Type::Poly(ps), Type::Function(_)) => {
                    let mut v: Vec<Type> = ps.to_vec();
                    v.push(ty);
                    r.fields[i].ty = Type::Poly(Rc::from(v));
                    true
                }
                _ => false,
            }
        } else {
            r.index.insert(name.clone(), r.fields.len());
            r.fields.push(FieldInfo { name, ty, def });
            true
        }
    }

    pub fn set_field_type(&mut self, rec: RecId, name: &str, ty: Type) {
        let r = &mut self.records[rec as usize];
        if let Some(&i) = r.index.get(name) {
            r.fields[i].ty = ty;
        }
    }

    fn rec_subst(&self, rec: RecId, args: &[Type]) -> Subst {
        let r = &self.records[rec as usize];
        let mut s = Subst::new();
        for (i, p) in r.type_params.iter().enumerate() {
            if let Some(a) = args.get(i) {
                s.insert(p.id, a.clone());
            }
        }
        s
    }

    /// Looks up a field of a record (including inherited interface fields),
    /// with type arguments substituted.
    pub fn field(&self, rec: RecId, args: &[Type], name: &str) -> Option<(Type, Option<DefId>)> {
        self.field_depth(rec, args, name, 0)
    }

    fn field_depth(
        &self,
        rec: RecId,
        args: &[Type],
        name: &str,
        depth: u32,
    ) -> Option<(Type, Option<DefId>)> {
        if depth > 16 {
            return None;
        }
        let r = &self.records[rec as usize];
        if let Some(&i) = r.index.get(name) {
            let f = &r.fields[i];
            let s = self.rec_subst(rec, args);
            let ty = if s.is_empty() {
                f.ty.clone()
            } else {
                subst(&f.ty, &s)
            };
            return Some((ty, f.def));
        }
        let s = self.rec_subst(rec, args);
        for iface in &r.interfaces {
            let iface = if s.is_empty() {
                iface.clone()
            } else {
                subst(iface, &s)
            };
            if let Type::Record(ir, iargs) = iface {
                if let Some(found) = self.field_depth(ir, &iargs, name, depth + 1) {
                    return Some(found);
                }
            }
        }
        None
    }

    /// All fields, including inherited ones, with substitution applied.
    pub fn all_fields(&self, rec: RecId, args: &[Type]) -> Vec<(Rc<str>, Type, Option<DefId>)> {
        let mut out: Vec<(Rc<str>, Type, Option<DefId>)> = Vec::new();
        let mut seen = std::collections::HashSet::new();
        self.collect_fields(rec, args, &mut out, &mut seen, 0);
        out
    }

    fn collect_fields(
        &self,
        rec: RecId,
        args: &[Type],
        out: &mut Vec<(Rc<str>, Type, Option<DefId>)>,
        seen: &mut std::collections::HashSet<Rc<str>>,
        depth: u32,
    ) {
        if depth > 16 {
            return;
        }
        let r = &self.records[rec as usize];
        let s = self.rec_subst(rec, args);
        for f in &r.fields {
            if seen.insert(f.name.clone()) {
                let ty = if s.is_empty() {
                    f.ty.clone()
                } else {
                    subst(&f.ty, &s)
                };
                out.push((f.name.clone(), ty, f.def));
            }
        }
        for iface in &r.interfaces {
            let iface = if s.is_empty() {
                iface.clone()
            } else {
                subst(iface, &s)
            };
            if let Type::Record(ir, iargs) = iface {
                self.collect_fields(ir, &iargs, out, seen, depth + 1);
            }
        }
    }

    pub fn meta(&self, rec: RecId, args: &[Type], name: &str) -> Option<Type> {
        self.meta_depth(rec, args, name, 0)
    }

    fn meta_depth(&self, rec: RecId, args: &[Type], name: &str, depth: u32) -> Option<Type> {
        if depth > 16 {
            return None;
        }
        let r = &self.records[rec as usize];
        let s = self.rec_subst(rec, args);
        if let Some(t) = r.meta.get(name) {
            return Some(if s.is_empty() {
                t.clone()
            } else {
                subst(t, &s)
            });
        }
        for iface in &r.interfaces {
            let iface = if s.is_empty() {
                iface.clone()
            } else {
                subst(iface, &s)
            };
            if let Type::Record(ir, iargs) = iface {
                if let Some(t) = self.meta_depth(ir, &iargs, name, depth + 1) {
                    return Some(t);
                }
            }
        }
        None
    }

    pub fn array_elem(&self, rec: RecId, args: &[Type]) -> Option<Type> {
        let r = &self.records[rec as usize];
        let e = r.array_elem.clone()?;
        let s = self.rec_subst(rec, args);
        Some(if s.is_empty() { e } else { subst(&e, &s) })
    }

    /// Does record `a` declare (transitively) that it implements `b`?
    pub fn implements(&self, a: RecId, b: RecId, depth: u32) -> bool {
        if a == b {
            return true;
        }
        if depth > 16 {
            return false;
        }
        self.records[a as usize].interfaces.iter().any(|i| match i {
            Type::Record(ir, _) => self.implements(*ir, b, depth + 1),
            _ => false,
        })
    }

    // ------------------------------------------------------------ display

    pub fn show(&self, t: &Type) -> String {
        let mut s = String::new();
        self.show_into(t, &mut s, 0);
        s
    }

    fn show_into(&self, t: &Type, out: &mut String, depth: u32) {
        if depth > 8 {
            out.push_str("...");
            return;
        }
        let d = depth + 1;
        match t {
            Type::Unknown => out.push_str("<unknown type>"),
            Type::Any => out.push_str("any"),
            Type::Nil => out.push_str("nil"),
            Type::Boolean => out.push_str("boolean"),
            Type::Integer => out.push_str("integer"),
            Type::Number => out.push_str("number"),
            Type::String => out.push_str("string"),
            Type::Thread => out.push_str("thread"),
            Type::Userdata => out.push_str("userdata"),
            Type::StrLit(s) => {
                out.push_str("string \"");
                out.push_str(s);
                out.push('"');
            }
            Type::Function(f) => self.show_fn(f, out, d),
            Type::Poly(fs) => {
                out.push_str(&format!(
                    "polymorphic function (with {} variants)",
                    fs.len()
                ));
            }
            Type::Array(e) => {
                out.push('{');
                self.show_into(e, out, d);
                out.push('}');
            }
            Type::Map(k, v) => {
                out.push('{');
                self.show_into(k, out, d);
                out.push_str(" : ");
                self.show_into(v, out, d);
                out.push('}');
            }
            Type::Tuple(ts) => {
                out.push('{');
                for (i, t) in ts.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    self.show_into(t, out, d);
                }
                out.push('}');
            }
            Type::Record(r, args) => {
                let info = &self.records[*r as usize];
                out.push_str(&info.name);
                if !args.is_empty() {
                    out.push('<');
                    for (i, a) in args.iter().enumerate() {
                        if i > 0 {
                            out.push_str(", ");
                        }
                        self.show_into(a, out, d);
                    }
                    out.push('>');
                }
            }
            Type::Enum(e) => out.push_str(&self.enums[*e as usize].name),
            Type::Union(ts) => {
                for (i, t) in ts.iter().enumerate() {
                    if i > 0 {
                        out.push_str(" | ");
                    }
                    let paren = matches!(t, Type::Function(_));
                    if paren {
                        out.push('(');
                    }
                    self.show_into(t, out, d);
                    if paren {
                        out.push(')');
                    }
                }
            }
            Type::TypeVar(_, n) => out.push_str(n),
            Type::TypeDecl(t) => {
                out.push_str("type ");
                self.show_into(t, out, d);
            }
            Type::GenericAlias(a) => out.push_str(&self.aliases[*a as usize].name),
            Type::TableLit(tl) => {
                out.push('{');
                let mut first = true;
                for t in &tl.array {
                    if !first {
                        out.push_str(", ");
                    }
                    first = false;
                    self.show_into(t, out, d);
                }
                for (k, t) in &tl.fields {
                    if !first {
                        out.push_str(", ");
                    }
                    first = false;
                    out.push_str(k);
                    out.push_str(": ");
                    self.show_into(t, out, d);
                }
                out.push('}');
            }
        }
    }

    pub fn show_fn(&self, f: &FnType, out: &mut String, d: u32) {
        out.push_str("function");
        self.show_type_params(&f.type_params, out);
        out.push('(');
        self.show_params(f, out, d, false);
        out.push(')');
        self.show_rets(f, out, d);
    }

    pub fn show_type_params(&self, tps: &[TypeParam], out: &mut String) {
        if !tps.is_empty() {
            out.push('<');
            for (i, p) in tps.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                out.push_str(&p.name);
            }
            out.push('>');
        }
    }

    pub fn show_params(&self, f: &FnType, out: &mut String, d: u32, names: bool) {
        let mut first = true;
        for p in &f.params {
            if !first {
                out.push_str(", ");
            }
            first = false;
            match (&p.name, names) {
                (Some(n), true) => {
                    out.push_str(n);
                    if p.opt {
                        out.push('?');
                    }
                    out.push_str(": ");
                }
                _ => {
                    if p.opt {
                        out.push_str("? ");
                    }
                }
            }
            self.show_into(&p.ty, out, d);
        }
        if let Some(va) = &f.varargs {
            if !first {
                out.push_str(", ");
            }
            if names {
                out.push_str("...: ");
                self.show_into(va, out, d);
            } else {
                self.show_into(va, out, d);
                out.push_str("...");
            }
        }
    }

    pub fn show_rets(&self, f: &FnType, out: &mut String, d: u32) {
        if f.rets.is_empty() {
            return;
        }
        out.push_str(": ");
        let paren = f.rets.len() > 1 || f.rets_va;
        if paren {
            out.push('(');
        }
        for (i, t) in f.rets.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            self.show_into(t, out, d);
        }
        if f.rets_va {
            out.push_str("...");
        }
        if paren {
            out.push(')');
        }
    }

    // ------------------------------------------------------------ relations

    pub fn is_a(&self, a: &Type, b: &Type) -> bool {
        self.is_a_depth(a, b, 0)
    }

    fn is_a_depth(&self, a: &Type, b: &Type, depth: u32) -> bool {
        use Type::*;
        if depth > 12 {
            return true;
        }
        let d = depth + 1;
        match (a, b) {
            (Unknown, _) | (_, Unknown) => true,
            (TypeVar(..), _) | (_, TypeVar(..)) => true,
            (_, Any) => true,
            (Nil, _) => true,
            (GenericAlias(_), _) | (_, GenericAlias(_)) => true,
            (Union(xs), _) => xs.iter().all(|x| self.is_a_depth(x, b, d)),
            (_, Union(ys)) => ys.iter().any(|y| self.is_a_depth(a, y, d)),
            (Any, _) => false,
            (Boolean, Boolean)
            | (Integer, Integer)
            | (Number, Number)
            | (Integer, Number)
            | (String, String)
            | (Thread, Thread)
            | (Userdata, Userdata) => true,
            (StrLit(_), String) => true,
            (StrLit(s), Enum(e)) => self.enums[*e as usize].members.iter().any(|m| m == s),
            (StrLit(x), StrLit(y)) => x == y,
            (Enum(_), String) => true,
            (Enum(x), Enum(y)) => {
                x == y || {
                    let ym = &self.enums[*y as usize].members;
                    self.enums[*x as usize]
                        .members
                        .iter()
                        .all(|m| ym.contains(m))
                }
            }
            (Function(_) | Poly(_), Function(_) | Poly(_)) => true,
            (Array(x), Array(y)) => self.is_a_depth(x, y, d),
            (Tuple(xs), Array(y)) => xs.iter().all(|x| self.is_a_depth(x, y, d)),
            (Tuple(xs), Tuple(ys)) => {
                xs.len() <= ys.len()
                    && xs
                        .iter()
                        .zip(ys.iter())
                        .all(|(x, y)| self.is_a_depth(x, y, d))
            }
            (Array(x), Tuple(ys)) => ys.iter().all(|y| self.is_a_depth(x, y, d)),
            (Map(k1, v1), Map(k2, v2)) => self.is_a_depth(k1, k2, d) && self.is_a_depth(v1, v2, d),
            (Array(x), Map(k, v)) => self.is_a_depth(&Integer, k, d) && self.is_a_depth(x, v, d),
            (Tuple(xs), Map(k, v)) => {
                self.is_a_depth(&Integer, k, d) && xs.iter().all(|x| self.is_a_depth(x, v, d))
            }
            (Record(r, args), Array(y)) => {
                let info = &self.records[*r as usize];
                if info.open {
                    return true;
                }
                match self.array_elem(*r, args) {
                    Some(e) => self.is_a_depth(&e, y, d),
                    None => false,
                }
            }
            (Record(..), Map(..)) => true,
            (Record(r1, _), Record(r2, _)) => {
                if r1 == r2 || self.records[*r1 as usize].open || self.records[*r2 as usize].open {
                    return true;
                }
                if self.implements(*r1, *r2, 0) {
                    return true;
                }
                // structural compatibility with interfaces
                let target = &self.records[*r2 as usize];
                target.is_interface
                    && target
                        .fields
                        .iter()
                        .all(|f| self.records[*r1 as usize].index.contains_key(&f.name))
            }
            (Record(r, _), Userdata) | (Userdata, Record(r, _)) => {
                let info = &self.records[*r as usize];
                info.is_userdata || info.open
            }
            (Map(..) | Tuple(_), Record(r, _)) => self.records[*r as usize].open,
            (TableLit(_), TableLit(_)) => true,
            (TableLit(t), _) => self.table_lit_is_a(t, b, d),
            (Array(x), Record(r, args)) => match self.array_elem(*r, args) {
                Some(e) => self.is_a_depth(x, &e, d),
                None => self.records[*r as usize].open,
            },
            (TypeDecl(_), Boolean | Integer | Number | String | StrLit(_) | Enum(_) | Thread) => {
                false
            }
            (TypeDecl(_), _) => true,
            (_, TypeDecl(_)) => true,
            _ => false,
        }
    }

    fn table_lit_is_a(&self, t: &TableLit, b: &Type, d: u32) -> bool {
        use Type::*;
        match b {
            Any | Unknown | TypeVar(..) => true,
            Union(ys) => ys.iter().any(|y| self.table_lit_is_a(t, y, d)),
            Record(r, args) => {
                let info = &self.records[*r as usize];
                if info.open {
                    return true;
                }
                for (k, v) in &t.fields {
                    match self.field(*r, args, k) {
                        Some((ft, _)) => {
                            if !self.is_a_depth(v, &ft, d) {
                                return false;
                            }
                        }
                        None => return false,
                    }
                }
                if !t.array.is_empty() {
                    match self.array_elem(*r, args) {
                        Some(e) => t.array.iter().all(|x| self.is_a_depth(x, &e, d)),
                        None => false,
                    }
                } else {
                    true
                }
            }
            Array(e) => t.fields.is_empty() && t.array.iter().all(|x| self.is_a_depth(x, e, d)),
            Map(k, v) => {
                t.fields.iter().all(|(name, x)| {
                    self.is_a_depth(&StrLit(name.clone()), k, d) && self.is_a_depth(x, v, d)
                }) && (t.array.is_empty() || self.is_a_depth(&Integer, k, d))
                    && t.array.iter().all(|x| self.is_a_depth(x, v, d))
                    && t.keyed
                        .iter()
                        .all(|(kt, vt)| self.is_a_depth(kt, k, d) && self.is_a_depth(vt, v, d))
            }
            Tuple(ts) => {
                t.fields.is_empty()
                    && t.array.len() <= ts.len()
                    && t.array
                        .iter()
                        .zip(ts.iter())
                        .all(|(x, y)| self.is_a_depth(x, y, d))
            }
            Userdata => false,
            TypeDecl(_) => true,
            _ => false,
        }
    }

    /// Unifies a (possibly generic) parameter type with an argument type,
    /// recording type-variable bindings.
    pub fn bind(&self, param: &Type, arg: &Type, s: &mut Subst, tvs: &[u32]) {
        self.bind_depth(param, arg, s, tvs, 0)
    }

    fn bind_depth(&self, param: &Type, arg: &Type, s: &mut Subst, tvs: &[u32], depth: u32) {
        use Type::*;
        if depth > 10 {
            return;
        }
        let d = depth + 1;
        match (param, arg) {
            (TypeVar(id, _), _) if tvs.contains(id) => {
                if matches!(arg, Unknown | Nil) {
                    return;
                }
                let a = widen(arg);
                match s.get(id) {
                    None => {
                        s.insert(*id, a);
                    }
                    Some(prev) => {
                        // widen integer to number when both appear
                        if matches!((prev, &a), (Integer, Number)) {
                            s.insert(*id, Number);
                        }
                    }
                }
            }
            (Array(p), Array(a)) => self.bind_depth(p, a, s, tvs, d),
            (Array(p), Tuple(ts)) => {
                if let Some(a) = ts.first() {
                    self.bind_depth(p, a, s, tvs, d)
                }
            }
            (Array(p), Record(r, args)) => {
                if let Some(e) = self.array_elem(*r, args) {
                    self.bind_depth(p, &e, s, tvs, d)
                }
            }
            (Array(p), TableLit(t)) => {
                if let Some(a) = t.array.first() {
                    self.bind_depth(p, a, s, tvs, d)
                }
            }
            (Map(pk, pv), Map(ak, av)) => {
                self.bind_depth(pk, ak, s, tvs, d);
                self.bind_depth(pv, av, s, tvs, d);
            }
            (Map(pk, pv), Array(a)) => {
                self.bind_depth(pk, &Integer, s, tvs, d);
                self.bind_depth(pv, a, s, tvs, d);
            }
            (Map(pk, pv), TableLit(t)) => {
                if let Some((_, v)) = t.fields.first() {
                    self.bind_depth(pk, &String, s, tvs, d);
                    self.bind_depth(pv, v, s, tvs, d);
                } else if let Some(v) = t.array.first() {
                    self.bind_depth(pk, &Integer, s, tvs, d);
                    self.bind_depth(pv, v, s, tvs, d);
                }
            }
            (Tuple(ps), Tuple(as_)) => {
                for (p, a) in ps.iter().zip(as_.iter()) {
                    self.bind_depth(p, a, s, tvs, d);
                }
            }
            (Tuple(ps), Array(a)) => {
                for p in ps.iter() {
                    self.bind_depth(p, a, s, tvs, d);
                }
            }
            (Record(pr, pargs), Record(ar, aargs)) if pr == ar => {
                for (p, a) in pargs.iter().zip(aargs.iter()) {
                    self.bind_depth(p, a, s, tvs, d);
                }
            }
            (Function(pf), Function(af)) => {
                for (pp, ap) in pf.params.iter().zip(af.params.iter()) {
                    self.bind_depth(&pp.ty, &ap.ty, s, tvs, d);
                }
                for (pr, ar) in pf.rets.iter().zip(af.rets.iter()) {
                    self.bind_depth(pr, ar, s, tvs, d);
                }
            }
            (Union(ps), _) => {
                // bind T in `T | nil`-like unions when the other members don't match
                let vars: Vec<&Type> = ps
                    .iter()
                    .filter(|p| matches!(p, TypeVar(id, _) if tvs.contains(id)))
                    .collect();
                if vars.len() == 1
                    && !ps
                        .iter()
                        .any(|p| !matches!(p, TypeVar(..)) && self.is_a(arg, p))
                {
                    self.bind_depth(vars[0], arg, s, tvs, d);
                }
            }
            (TypeDecl(p), TypeDecl(a)) => self.bind_depth(p, a, s, tvs, d),
            _ => {}
        }
    }
}

/// Drops literal-ness: `string "x"` → `string`.
pub fn widen(t: &Type) -> Type {
    match t {
        Type::StrLit(_) => Type::String,
        Type::Union(ts) => union_of(ts.iter().map(widen).collect()),
        _ => t.clone(),
    }
}

pub fn subst(t: &Type, s: &Subst) -> Type {
    use Type::*;
    match t {
        TypeVar(id, _) => s.get(id).cloned().unwrap_or_else(|| t.clone()),
        Function(f) => Function(Rc::new(subst_fn(f, s))),
        Poly(fs) => Poly(fs.iter().map(|f| subst(f, s)).collect::<Vec<_>>().into()),
        Array(e) => Array(Rc::new(subst(e, s))),
        Map(k, v) => Map(Rc::new(subst(k, s)), Rc::new(subst(v, s))),
        Tuple(ts) => Tuple(ts.iter().map(|t| subst(t, s)).collect::<Vec<_>>().into()),
        Record(r, args) => Record(
            *r,
            args.iter().map(|t| subst(t, s)).collect::<Vec<_>>().into(),
        ),
        Union(ts) => union_of(ts.iter().map(|t| subst(t, s)).collect()),
        TypeDecl(t) => TypeDecl(Rc::new(subst(t, s))),
        _ => t.clone(),
    }
}

pub fn subst_fn(f: &FnType, s: &Subst) -> FnType {
    FnType {
        type_params: f.type_params.clone(),
        params: f
            .params
            .iter()
            .map(|p| Param {
                name: p.name.clone(),
                ty: subst(&p.ty, s),
                opt: p.opt,
            })
            .collect(),
        varargs: f.varargs.as_ref().map(|v| subst(v, s)),
        rets: f.rets.iter().map(|t| subst(t, s)).collect(),
        rets_va: f.rets_va,
        is_method: f.is_method,
    }
}

/// Replaces the given type variables with `Unknown`.
pub fn erase_vars(t: &Type, tvs: &[u32]) -> Type {
    let s: Subst = tvs.iter().map(|id| (*id, Type::Unknown)).collect();
    subst(t, &s)
}

/// Builds a flattened, de-duplicated union.
pub fn union_of(types: Vec<Type>) -> Type {
    let mut out: Vec<Type> = Vec::new();
    for t in types {
        let items: Vec<Type> = match t {
            Type::Union(ts) => ts.to_vec(),
            other => vec![other],
        };
        for it in items {
            if matches!(it, Type::Unknown) {
                return Type::Unknown;
            }
            if !out.iter().any(|o| same(o, &it)) {
                out.push(it);
            }
        }
    }
    match out.len() {
        0 => Type::Nil,
        1 => out.pop().unwrap(),
        _ => Type::Union(out.into()),
    }
}

/// Structural identity (used for de-duplication and narrowing).
pub fn same(a: &Type, b: &Type) -> bool {
    use Type::*;
    match (a, b) {
        (Unknown, Unknown)
        | (Any, Any)
        | (Nil, Nil)
        | (Boolean, Boolean)
        | (Integer, Integer)
        | (Number, Number)
        | (String, String)
        | (Thread, Thread)
        | (Userdata, Userdata) => true,
        (StrLit(x), StrLit(y)) => x == y,
        (Function(x), Function(y)) => Rc::ptr_eq(x, y),
        (Array(x), Array(y)) => same(x, y),
        (Map(k1, v1), Map(k2, v2)) => same(k1, k2) && same(v1, v2),
        (Tuple(x), Tuple(y)) => {
            x.len() == y.len() && x.iter().zip(y.iter()).all(|(a, b)| same(a, b))
        }
        (Record(r1, a1), Record(r2, a2)) => {
            r1 == r2 && a1.len() == a2.len() && a1.iter().zip(a2.iter()).all(|(a, b)| same(a, b))
        }
        (Enum(x), Enum(y)) => x == y,
        (Union(x), Union(y)) => {
            x.len() == y.len() && x.iter().all(|a| y.iter().any(|b| same(a, b)))
        }
        (TypeVar(x, _), TypeVar(y, _)) => x == y,
        (TypeDecl(x), TypeDecl(y)) => same(x, y),
        _ => false,
    }
}

impl Type {
    pub fn is_unknownish(&self) -> bool {
        matches!(self, Type::Unknown | Type::TypeVar(..))
    }
}
