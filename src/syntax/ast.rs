//! Abstract syntax tree for Teal.

use super::Span;

#[derive(Clone, Debug)]
pub struct Name {
    pub text: String,
    pub span: Span,
}

impl Name {
    pub fn is_missing(&self) -> bool {
        self.text.is_empty()
    }
}

#[derive(Clone, Debug)]
pub struct TypeExpr {
    pub kind: TypeExprKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub enum TypeExprKind {
    /// `a.b.C<args>`; builtin type names (`integer`, `any`, ...) are nominals too.
    Nominal {
        names: Vec<Name>,
        args: Vec<TypeExpr>,
    },
    Array(Box<TypeExpr>),
    Map(Box<TypeExpr>, Box<TypeExpr>),
    Tuple(Vec<TypeExpr>),
    Function(Box<FnTypeExpr>),
    Union(Vec<TypeExpr>),
    Nil,
    Error,
}

#[derive(Clone, Debug)]
pub struct TypeParamExpr {
    pub name: Name,
    pub constraint: Option<TypeExpr>,
}

#[derive(Clone, Debug)]
pub struct ParamTypeExpr {
    pub name: Option<Name>,
    pub ty: TypeExpr,
    pub opt: bool,
}

#[derive(Clone, Debug, Default)]
pub struct RetsExpr {
    pub types: Vec<TypeExpr>,
    pub varargs: bool,
}

#[derive(Clone, Debug)]
pub struct FnTypeExpr {
    pub type_params: Vec<TypeParamExpr>,
    pub params: Vec<ParamTypeExpr>,
    /// Type of trailing `...` / `T...` parameter.
    pub varargs: Option<TypeExpr>,
    pub rets: RetsExpr,
    /// `function` with no parameter list: `function(any...): any...`.
    pub bare: bool,
}

#[derive(Clone, Debug)]
pub struct Param {
    pub name: Name,
    pub ty: Option<TypeExpr>,
    pub opt: bool,
    pub is_varargs: bool,
}

#[derive(Clone, Debug)]
pub struct FuncBody {
    pub type_params: Vec<TypeParamExpr>,
    pub params: Vec<Param>,
    pub rets: Option<RetsExpr>,
    pub body: Block,
    /// From `function` keyword to `end`.
    pub span: Span,
}

#[derive(Clone, Debug, Default)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub span: Span,
}

#[derive(Clone, Debug)]
pub struct AttribName {
    pub name: Name,
    pub attrib: Option<Name>,
}

#[derive(Clone, Debug)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}

#[derive(Clone, Debug)]
#[allow(clippy::large_enum_variant)]
pub enum StmtKind {
    Local {
        names: Vec<AttribName>,
        types: Option<Vec<TypeExpr>>,
        values: Vec<Expr>,
    },
    Global {
        names: Vec<AttribName>,
        types: Option<Vec<TypeExpr>>,
        values: Vec<Expr>,
    },
    LocalFunction {
        name: Name,
        func: Box<FuncBody>,
    },
    /// `function a.b.c:m()` / `global function f()` / `function f()`.
    Function {
        path: Vec<Name>,
        method: bool,
        func: Box<FuncBody>,
        explicit_global: bool,
    },
    TypeDecl {
        is_global: bool,
        name: Name,
        type_params: Vec<TypeParamExpr>,
        def: Box<TypeDef>,
    },
    /// `local macroexp name(...)` — treated like a local function declaration.
    Macroexp {
        name: Name,
        func: Box<FuncBody>,
    },
    Assign {
        targets: Vec<Expr>,
        values: Vec<Expr>,
    },
    /// Expression statement: normally a call, but kept for erroneous code too.
    Expr(Expr),
    Do(Block),
    While {
        cond: Expr,
        body: Block,
    },
    Repeat {
        body: Block,
        cond: Expr,
    },
    If {
        arms: Vec<(Expr, Block)>,
        else_: Option<Block>,
    },
    NumFor {
        var: Name,
        start: Expr,
        end: Expr,
        step: Option<Expr>,
        body: Block,
    },
    GenFor {
        vars: Vec<Name>,
        exprs: Vec<Expr>,
        body: Block,
    },
    Return(Vec<Expr>),
    Break,
    Goto(Name),
    Label(Name),
    Error,
}

#[derive(Clone, Debug)]
pub enum TypeDef {
    Record(RecordBody),
    Enum(Vec<(String, Span)>),
    Alias(TypeExpr),
    /// `local type T = require("mod")` (possibly followed by `.Field`s).
    Require(Expr),
}

#[derive(Clone, Debug)]
pub struct RecordBody {
    pub is_interface: bool,
    pub array_elem: Option<TypeExpr>,
    pub interfaces: Vec<TypeExpr>,
    pub is_userdata: bool,
    pub where_clause: Option<Expr>,
    pub entries: Vec<RecordEntry>,
}

#[derive(Clone, Debug)]
pub enum RecordEntry {
    Field {
        name: Name,
        ty: TypeExpr,
        is_meta: bool,
        start: u32,
    },
    Nested {
        name: Name,
        type_params: Vec<TypeParamExpr>,
        def: Box<TypeDef>,
        start: u32,
    },
}

#[derive(Clone, Debug)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    Or,
    And,
    Lt,
    Gt,
    Le,
    Ge,
    Ne,
    Eq,
    BOr,
    BXor,
    BAnd,
    Shl,
    Shr,
    Concat,
    Add,
    Sub,
    Mul,
    Div,
    IDiv,
    Mod,
    Pow,
}

impl BinOp {
    pub fn as_str(self) -> &'static str {
        use BinOp::*;
        match self {
            Or => "or",
            And => "and",
            Lt => "<",
            Gt => ">",
            Le => "<=",
            Ge => ">=",
            Ne => "~=",
            Eq => "==",
            BOr => "|",
            BXor => "~",
            BAnd => "&",
            Shl => "<<",
            Shr => ">>",
            Concat => "..",
            Add => "+",
            Sub => "-",
            Mul => "*",
            Div => "/",
            IDiv => "//",
            Mod => "%",
            Pow => "^",
        }
    }

    pub fn metamethod(self) -> Option<&'static str> {
        use BinOp::*;
        Some(match self {
            Add => "__add",
            Sub => "__sub",
            Mul => "__mul",
            Div => "__div",
            IDiv => "__idiv",
            Mod => "__mod",
            Pow => "__pow",
            Concat => "__concat",
            BAnd => "__band",
            BOr => "__bor",
            BXor => "__bxor",
            Shl => "__shl",
            Shr => "__shr",
            Lt => "__lt",
            Le => "__le",
            Gt => "__lt",
            Ge => "__le",
            Eq | Ne => "__eq",
            And | Or => return None,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnOp {
    Not,
    Neg,
    Len,
    BNot,
}

#[derive(Clone, Debug)]
pub enum TableItem {
    Positional(Expr),
    Named {
        name: Name,
        ty: Option<TypeExpr>,
        value: Expr,
    },
    Keyed {
        key: Expr,
        value: Expr,
    },
}

#[derive(Clone, Debug)]
pub enum ExprKind {
    Nil,
    True,
    False,
    Varargs,
    Integer,
    Float,
    Str(String),
    Name(Name),
    Function(Box<FuncBody>),
    Table(Vec<TableItem>),
    Index {
        obj: Box<Expr>,
        key: Box<Expr>,
    },
    /// `obj.name`; `name` is empty when missing (incomplete code). `dot` is the offset of `.`.
    Field {
        obj: Box<Expr>,
        name: Name,
        dot: u32,
    },
    Call {
        callee: Box<Expr>,
        args: Vec<Expr>,
        args_span: Span,
    },
    MethodCall {
        obj: Box<Expr>,
        name: Name,
        colon: u32,
        args: Vec<Expr>,
        args_span: Span,
    },
    Paren(Box<Expr>),
    Binary {
        op: BinOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
        op_span: Span,
    },
    Unary {
        op: UnOp,
        expr: Box<Expr>,
    },
    Cast {
        expr: Box<Expr>,
        types: Vec<TypeExpr>,
    },
    Is {
        expr: Box<Expr>,
        ty: TypeExpr,
    },
    Error,
}

impl Expr {
    pub fn error(span: Span) -> Expr {
        Expr {
            kind: ExprKind::Error,
            span,
        }
    }

    /// Strips parentheses.
    pub fn unparen(&self) -> &Expr {
        match &self.kind {
            ExprKind::Paren(e) => e.unparen(),
            _ => self,
        }
    }

    /// Whether this expression can produce multiple values (call or `...`).
    pub fn is_multi(&self) -> bool {
        matches!(
            self.kind,
            ExprKind::Call { .. } | ExprKind::MethodCall { .. } | ExprKind::Varargs
        )
    }

    /// `require("x")` → `"x"`.
    pub fn require_name(&self) -> Option<&str> {
        if let ExprKind::Call { callee, args, .. } = &self.kind {
            if let ExprKind::Name(n) = &callee.kind {
                if n.text == "require" && args.len() == 1 {
                    if let ExprKind::Str(s) = &args[0].kind {
                        return Some(s);
                    }
                }
            }
        }
        None
    }
}
