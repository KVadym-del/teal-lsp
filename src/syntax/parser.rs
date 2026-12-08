//! Error-tolerant recursive descent parser for Teal.
//!
//! The grammar mirrors the reference implementation (`tl.tl`, 0.24). On errors
//! the parser records a diagnostic and keeps going, producing partial nodes so
//! that IDE features keep working on incomplete code.

use super::ast::*;
use super::lexer::{lex, unquote, Comment, Token, TokenKind};
use super::Span;

pub struct ParseResult {
    pub block: Block,
    pub errors: Vec<(Span, String)>,
    pub comments: Vec<Comment>,
}

pub fn parse(src: &str) -> ParseResult {
    let lexed = lex(src);
    let mut p = Parser {
        src,
        toks: lexed.tokens,
        pos: 0,
        errors: lexed.errors,
    };
    let block = p.block(true);
    let mut errors = p.errors;
    errors.sort_by_key(|(s, _)| s.start);
    errors.dedup_by_key(|(s, _)| s.start);
    ParseResult {
        block,
        errors,
        comments: lexed.comments,
    }
}

struct Parser<'a> {
    src: &'a str,
    toks: Vec<Token>,
    pos: usize,
    errors: Vec<(Span, String)>,
}

const BLOCK_END: &[&str] = &["end", "else", "elseif", "until"];

impl<'a> Parser<'a> {
    // ---------------------------------------------------------------- helpers

    fn tok(&self) -> Token {
        self.toks[self.pos]
    }

    fn tok_at(&self, n: usize) -> Token {
        self.toks[(self.pos + n).min(self.toks.len() - 1)]
    }

    fn text_of(&self, t: Token) -> &'a str {
        &self.src[t.span.range()]
    }

    fn text(&self) -> &'a str {
        self.text_of(self.tok())
    }

    fn text_at(&self, n: usize) -> &'a str {
        let t = self.tok_at(n);
        if t.kind == TokenKind::String {
            ""
        } else {
            self.text_of(t)
        }
    }

    fn at(&self, s: &str) -> bool {
        let t = self.tok();
        t.kind != TokenKind::String && t.kind != TokenKind::Eof && self.text_of(t) == s
    }

    fn at_eof(&self) -> bool {
        self.tok().kind == TokenKind::Eof
    }

    fn at_ident(&self) -> bool {
        self.tok().kind == TokenKind::Ident
    }

    fn advance(&mut self) -> Token {
        let t = self.tok();
        if self.pos < self.toks.len() - 1 {
            self.pos += 1;
        }
        t
    }

    fn eat(&mut self, s: &str) -> bool {
        if self.at(s) {
            self.advance();
            true
        } else {
            false
        }
    }

    fn start(&self) -> u32 {
        self.tok().span.start
    }

    fn prev_end(&self) -> u32 {
        if self.pos == 0 {
            0
        } else {
            self.toks[self.pos - 1].span.end
        }
    }

    fn span_from(&self, start: u32) -> Span {
        Span {
            start,
            end: self.prev_end().max(start),
        }
    }

    fn error(&mut self, span: Span, msg: impl Into<String>) {
        if self
            .errors
            .last()
            .is_some_and(|(s, _)| s.start == span.start)
        {
            return;
        }
        self.errors.push((span, msg.into()));
    }

    fn error_here(&mut self, msg: impl Into<String>) {
        let t = self.tok();
        let span = if t.kind == TokenKind::Eof {
            Span::new(self.prev_end() as usize, self.prev_end() as usize)
        } else {
            t.span
        };
        self.error(span, msg);
    }

    fn describe_current(&self) -> String {
        match self.tok().kind {
            TokenKind::Eof => "end of file".to_string(),
            _ => format!("'{}'", self.text()),
        }
    }

    fn expect(&mut self, s: &str) -> bool {
        if self.eat(s) {
            true
        } else {
            let msg = format!(
                "syntax error, expected '{}' but got {}",
                s,
                self.describe_current()
            );
            self.error_here(msg);
            false
        }
    }

    fn expect_closing(&mut self, s: &str, opener: &str, open_at: u32) {
        if !self.eat(s) {
            let (line, col) = self.line_col(open_at);
            let msg = format!(
                "syntax error, expected '{}' to close '{}' at {}:{} but got {}",
                s,
                opener,
                line,
                col,
                self.describe_current()
            );
            self.error_here(msg);
        }
    }

    fn line_col(&self, offset: u32) -> (usize, usize) {
        let before = &self.src[..offset as usize];
        let line = before.matches('\n').count() + 1;
        let col = before.len() - before.rfind('\n').map(|p| p + 1).unwrap_or(0) + 1;
        (line, col)
    }

    fn name(&mut self) -> Name {
        if self.at_ident() {
            let t = self.advance();
            Name {
                text: self.text_of(t).to_string(),
                span: t.span,
            }
        } else {
            let msg = format!(
                "syntax error, expected identifier but got {}",
                self.describe_current()
            );
            self.error_here(msg);
            let at = self.prev_end();
            Name {
                text: String::new(),
                span: Span { start: at, end: at },
            }
        }
    }

    // ---------------------------------------------------------------- blocks

    fn block(&mut self, toplevel: bool) -> Block {
        let start = self.start();
        let mut stmts = Vec::new();
        loop {
            while self.eat(";") {}
            if self.at_eof() {
                break;
            }
            if BLOCK_END.contains(&self.text()) && self.tok().kind == TokenKind::Keyword {
                if !toplevel {
                    break;
                }
                let msg = format!("syntax error, unexpected '{}'", self.text());
                self.error_here(msg);
                self.advance();
                continue;
            }
            let before = self.pos;
            let nerr = self.errors.len();
            let stmt = self.statement();
            stmts.push(stmt);
            if self.pos == before {
                self.advance();
            }
            if self.errors.len() > nerr {
                // resync: skip the remainder of the current line
                while !self.at_eof() && !self.tok().newline_before {
                    if BLOCK_END.contains(&self.text()) && self.tok().kind == TokenKind::Keyword {
                        break;
                    }
                    self.advance();
                }
            }
        }
        Block {
            stmts,
            span: self.span_from(start),
        }
    }

    fn statement(&mut self) -> Stmt {
        let start = self.start();
        let t = self.tok();
        let kind = if t.kind == TokenKind::String {
            self.expr_statement()
        } else {
            match self.text() {
                "local" => self.local_stmt(),
                "global"
                    if self.tok_at(1).kind == TokenKind::Ident || self.text_at(1) == "function" =>
                {
                    self.global_stmt()
                }
                "function" => {
                    self.advance();
                    self.function_stmt(start, false)
                }
                "if" => self.if_stmt(),
                "while" => {
                    self.advance();
                    let cond = self.expr();
                    self.expect("do");
                    let body = self.block(false);
                    self.expect_closing("end", "while", start);
                    StmtKind::While { cond, body }
                }
                "do" => {
                    self.advance();
                    let body = self.block(false);
                    self.expect_closing("end", "do", start);
                    StmtKind::Do(body)
                }
                "for" => self.for_stmt(),
                "repeat" => {
                    self.advance();
                    let body = self.block(false);
                    self.expect_closing("until", "repeat", start);
                    let cond = self.expr();
                    StmtKind::Repeat { body, cond }
                }
                "return" => {
                    self.advance();
                    let mut values = Vec::new();
                    if !self.at_eof()
                        && !self.at(";")
                        && !(BLOCK_END.contains(&self.text())
                            && self.tok().kind == TokenKind::Keyword)
                    {
                        values = self.expr_list();
                    }
                    self.eat(";");
                    StmtKind::Return(values)
                }
                "break" => {
                    self.advance();
                    StmtKind::Break
                }
                "goto" => {
                    self.advance();
                    StmtKind::Goto(self.name())
                }
                "::" => {
                    self.advance();
                    let n = self.name();
                    self.expect("::");
                    StmtKind::Label(n)
                }
                "type" | "record" | "enum" | "interface"
                    if self.tok_at(1).kind == TokenKind::Ident
                        && self.tok().kind == TokenKind::Ident =>
                {
                    let kw = self.text();
                    let msg = if kw == "type" {
                        "types need to be declared with 'local type' or 'global type'".to_string()
                    } else {
                        format!("{kw} needs to be declared with 'local {kw}' or 'global {kw}'")
                    };
                    self.error_here(msg);
                    self.type_declaration_stmt(false)
                }
                _ => self.expr_statement(),
            }
        };
        Stmt {
            kind,
            span: self.span_from(start),
        }
    }

    fn local_stmt(&mut self) -> StmtKind {
        let start = self.start();
        self.advance(); // local
        let next_ident = self.tok_at(1).kind == TokenKind::Ident;
        match self.text() {
            "function" => {
                self.advance();
                let name = self.name();
                let func = self.func_body(start);
                StmtKind::LocalFunction {
                    name,
                    func: Box::new(func),
                }
            }
            "macroexp" if next_ident => {
                self.advance();
                let name = self.name();
                let func = self.macroexp_body(start);
                StmtKind::Macroexp {
                    name,
                    func: Box::new(func),
                }
            }
            "type" | "record" | "enum" | "interface" if next_ident && self.at_ident() => {
                self.type_declaration_stmt(false)
            }
            _ => {
                let (names, types, values) = self.var_decls();
                StmtKind::Local {
                    names,
                    types,
                    values,
                }
            }
        }
    }

    fn global_stmt(&mut self) -> StmtKind {
        let start = self.start();
        self.advance(); // global
        let next_ident = self.tok_at(1).kind == TokenKind::Ident;
        match self.text() {
            "function" => {
                self.advance();
                self.function_stmt(start, true)
            }
            "type" | "record" | "enum" | "interface" if next_ident && self.at_ident() => {
                self.type_declaration_stmt(true)
            }
            _ => {
                let (names, types, values) = self.var_decls();
                StmtKind::Global {
                    names,
                    types,
                    values,
                }
            }
        }
    }

    /// At `type`/`record`/`enum`/`interface` keyword (after local/global).
    fn type_declaration_stmt(&mut self, is_global: bool) -> StmtKind {
        let start = self.start();
        let kw = self.text();
        self.advance();
        let name = self.name();
        let type_params = self.type_params_opt();
        let def = if kw == "type" {
            if is_global && !self.at("=") {
                TypeDef::Alias(TypeExpr {
                    kind: TypeExprKind::Error,
                    span: name.span,
                })
            } else {
                self.expect("=");
                self.type_definition()
            }
        } else {
            self.type_body(kw, start)
        };
        StmtKind::TypeDecl {
            is_global,
            name,
            type_params,
            def: Box::new(def),
        }
    }

    /// Right-hand side of `type X = ...`.
    fn type_definition(&mut self) -> TypeDef {
        let start = self.start();
        if self.at("require") && self.at_ident() {
            let e = self.expr();
            return TypeDef::Require(e);
        }
        match self.text() {
            "record" | "enum" | "interface" if self.at_ident() => {
                let kw = self.text();
                self.advance();
                // `type R = record<T> ... end`: type params are attached to the declaration
                let _ = self.type_params_opt();
                self.type_body(kw, start)
            }
            _ => TypeDef::Alias(self.ty()),
        }
    }

    /// Body of record/interface/enum after the name (and type params); consumes `end`.
    fn type_body(&mut self, kw: &str, start: u32) -> TypeDef {
        let def = if kw == "enum" {
            let mut members = Vec::new();
            while !self.at_eof() && !self.at("end") {
                let t = self.tok();
                if t.kind == TokenKind::String {
                    self.advance();
                    members.push((unquote(self.text_of(t)), t.span));
                } else {
                    let msg = format!(
                        "syntax error, expected a string but got {}",
                        self.describe_current()
                    );
                    self.error_here(msg);
                    if BLOCK_END.contains(&self.text()) || self.text() == "local" {
                        break;
                    }
                    self.advance();
                }
            }
            TypeDef::Enum(members)
        } else {
            TypeDef::Record(self.record_body(kw == "interface"))
        };
        self.expect_closing("end", kw, start);
        def
    }

    fn record_body(&mut self, is_interface: bool) -> RecordBody {
        let mut body = RecordBody {
            is_interface,
            array_elem: None,
            interfaces: Vec::new(),
            is_userdata: false,
            where_clause: None,
            entries: Vec::new(),
        };
        if self.at("{") {
            body.array_elem = self.array_interface();
        }
        if self.at("is") && self.at_ident() {
            self.advance();
            if self.at("{") {
                body.array_elem = self.array_interface();
                if self.eat(",") {
                    self.interface_list(&mut body);
                }
            } else {
                self.interface_list(&mut body);
            }
        }
        if self.at("where") && self.at_ident() {
            self.advance();
            body.where_clause = Some(self.expr());
        }
        while !self.at_eof() && !self.at("end") {
            let start = self.start();
            let next_is_colon = self.text_at(1) == ":";
            let t = self.text();
            if self.at_ident() && t == "userdata" && !next_is_colon {
                self.advance();
                body.is_userdata = true;
            } else if self.at("{") {
                self.error_here(
                    "syntax error: this syntax is no longer valid; declare array interface at the top with 'is {...}'",
                );
                self.ty();
            } else if self.at_ident() && t == "type" && !next_is_colon {
                self.advance();
                let name = self.name();
                let type_params = self.type_params_opt();
                self.expect("=");
                let def = self.type_definition();
                body.entries.push(RecordEntry::Nested {
                    name,
                    type_params,
                    def: Box::new(def),
                    start,
                });
            } else if self.at_ident()
                && matches!(t, "record" | "enum" | "interface")
                && !next_is_colon
            {
                self.advance();
                let name = self.name();
                let type_params = self.type_params_opt();
                let def = self.type_body(t, start);
                body.entries.push(RecordEntry::Nested {
                    name,
                    type_params,
                    def: Box::new(def),
                    start,
                });
            } else {
                let mut is_meta = false;
                if self.at_ident() && t == "metamethod" && !next_is_colon {
                    self.advance();
                    is_meta = true;
                }
                let name = if self.at("[") {
                    self.advance();
                    let st = self.tok();
                    let n = if st.kind == TokenKind::String {
                        self.advance();
                        Name {
                            text: unquote(self.text_of(st)),
                            span: st.span,
                        }
                    } else {
                        self.error_here("expected a string literal");
                        Name {
                            text: String::new(),
                            span: st.span,
                        }
                    };
                    self.expect("]");
                    n
                } else if self.tok().kind == TokenKind::Keyword && self.text_at(1) == ":" {
                    // tolerate keyword-named fields for recovery
                    let t = self.advance();
                    self.error(t.span, "syntax error, expected a field name");
                    Name {
                        text: self.text_of(t).to_string(),
                        span: t.span,
                    }
                } else {
                    let before = self.pos;
                    let n = self.name();
                    if self.pos == before {
                        self.advance();
                        continue;
                    }
                    n
                };
                if self.eat(":") {
                    let ty = self.ty();
                    if self.at("=") && self.text_at(1) == "macroexp" {
                        let s = self.start();
                        self.advance();
                        self.advance();
                        let _ = self.macroexp_body(s);
                    }
                    body.entries.push(RecordEntry::Field {
                        name,
                        ty,
                        is_meta,
                        start,
                    });
                } else if self.at("=") {
                    let msg = format!(
                        "syntax error: this syntax is no longer valid; use 'type {} = '...",
                        name.text
                    );
                    self.error_here(msg);
                    self.advance();
                    let _ = self.type_definition();
                } else {
                    self.error_here(
                        "syntax error: expected ':' for an attribute or '=' for a nested type",
                    );
                }
            }
        }
        body
    }

    fn array_interface(&mut self) -> Option<TypeExpr> {
        let t = self.base_type();
        match t.kind {
            TypeExprKind::Array(e) => Some(*e),
            TypeExprKind::Error => None,
            _ => {
                self.error(t.span, "expected an array declaration");
                None
            }
        }
    }

    fn interface_list(&mut self, body: &mut RecordBody) {
        loop {
            let t = self.base_type();
            let is_userdata = matches!(&t.kind, TypeExprKind::Nominal { names, args } if names.len() == 1 && names[0].text == "userdata" && args.is_empty());
            if is_userdata {
                body.is_userdata = true;
            } else if !matches!(t.kind, TypeExprKind::Error) {
                body.interfaces.push(t);
            }
            if !self.eat(",") {
                break;
            }
        }
    }

    fn var_decls(&mut self) -> (Vec<AttribName>, Option<Vec<TypeExpr>>, Vec<Expr>) {
        let mut names = Vec::new();
        loop {
            let name = self.name();
            let mut attrib = None;
            if self.at("<") {
                self.advance();
                let a = self.name();
                if !a.is_missing() && !matches!(a.text.as_str(), "const" | "close" | "total") {
                    self.error(a.span, format!("unknown variable annotation: {}", a.text));
                }
                attrib = Some(a);
                self.expect(">");
            }
            let missing = name.is_missing();
            names.push(AttribName { name, attrib });
            if missing || !self.eat(",") {
                break;
            }
        }
        let types = if self.eat(":") {
            Some(self.type_list_maybe_paren())
        } else {
            None
        };
        let values = if self.eat("=") {
            self.expr_list()
        } else {
            Vec::new()
        };
        (names, types, values)
    }

    /// `function` already consumed.
    fn function_stmt(&mut self, start: u32, explicit_global: bool) -> StmtKind {
        let mut path = vec![self.name()];
        let mut method = false;
        while self.at(".") {
            self.advance();
            path.push(self.name());
        }
        if self.at(":") {
            self.advance();
            path.push(self.name());
            method = true;
        }
        if explicit_global && path.len() > 1 {
            self.error(
                path[0].span,
                "record functions cannot be annotated as 'global'",
            );
        }
        let func = self.func_body(start);
        StmtKind::Function {
            path,
            method,
            func: Box::new(func),
            explicit_global,
        }
    }

    /// Parses `<T>(params): rets body end`. `start` is the offset of the `function` keyword.
    fn func_body(&mut self, start: u32) -> FuncBody {
        let type_params = self.type_params_opt();
        let params = self.params();
        let rets = if self.eat(":") {
            Some(self.rets(false))
        } else {
            None
        };
        let body = self.block(false);
        self.expect_closing("end", "function", start);
        FuncBody {
            type_params,
            params,
            rets,
            body,
            span: self.span_from(start),
        }
    }

    fn macroexp_body(&mut self, start: u32) -> FuncBody {
        let type_params = self.type_params_opt();
        let params = self.params();
        let rets = if self.eat(":") {
            Some(self.rets(false))
        } else {
            None
        };
        let rs = self.start();
        self.expect("return");
        let e = self.expr();
        let body = Block {
            stmts: vec![Stmt {
                kind: StmtKind::Return(vec![e]),
                span: self.span_from(rs),
            }],
            span: self.span_from(rs),
        };
        self.expect_closing("end", "macroexp", start);
        FuncBody {
            type_params,
            params,
            rets,
            body,
            span: self.span_from(start),
        }
    }

    fn params(&mut self) -> Vec<Param> {
        let mut params = Vec::new();
        if !self.expect("(") {
            return params;
        }
        while !self.at(")") && !self.at_eof() {
            let before = self.pos;
            if self.at("...") {
                let t = self.advance();
                let ty = if self.eat(":") { Some(self.ty()) } else { None };
                params.push(Param {
                    name: Name {
                        text: "...".into(),
                        span: t.span,
                    },
                    ty,
                    opt: true,
                    is_varargs: true,
                });
            } else {
                let name = self.name();
                let opt = self.eat("?");
                let ty = if self.eat(":") { Some(self.ty()) } else { None };
                params.push(Param {
                    name,
                    ty,
                    opt,
                    is_varargs: false,
                });
            }
            if !self.eat(",") {
                break;
            }
            if self.pos == before {
                break;
            }
        }
        self.expect(")");
        params
    }

    fn if_stmt(&mut self) -> StmtKind {
        let start = self.start();
        self.advance(); // if
        let mut arms = Vec::new();
        let cond = self.expr();
        self.expect("then");
        let body = self.block(false);
        arms.push((cond, body));
        let mut else_ = None;
        loop {
            if self.at("elseif") {
                self.advance();
                let cond = self.expr();
                self.expect("then");
                let body = self.block(false);
                arms.push((cond, body));
            } else if self.at("else") {
                self.advance();
                else_ = Some(self.block(false));
                break;
            } else {
                break;
            }
        }
        self.expect_closing("end", "if", start);
        StmtKind::If { arms, else_ }
    }

    fn for_stmt(&mut self) -> StmtKind {
        let start = self.start();
        self.advance(); // for
        if self.at_ident() && self.text_at(1) == "=" {
            let var = self.name();
            self.advance(); // =
            let s = self.expr();
            self.expect(",");
            let e = self.expr();
            let step = if self.eat(",") {
                Some(self.expr())
            } else {
                None
            };
            self.expect("do");
            let body = self.block(false);
            self.expect_closing("end", "for", start);
            StmtKind::NumFor {
                var,
                start: s,
                end: e,
                step,
                body,
            }
        } else {
            let mut vars = vec![self.name()];
            while self.eat(",") {
                vars.push(self.name());
            }
            self.expect("in");
            let exprs = self.expr_list();
            self.expect("do");
            let body = self.block(false);
            self.expect_closing("end", "for", start);
            StmtKind::GenFor { vars, exprs, body }
        }
    }

    fn expr_statement(&mut self) -> StmtKind {
        let e = self.expr();
        if matches!(e.kind, ExprKind::Call { .. } | ExprKind::MethodCall { .. }) {
            return StmtKind::Expr(e);
        }
        if self.at(",") || self.at("=") {
            let mut targets = vec![e];
            while self.eat(",") {
                targets.push(self.suffixed_expr());
            }
            for t in &targets {
                if !matches!(
                    t.kind,
                    ExprKind::Name(_)
                        | ExprKind::Index { .. }
                        | ExprKind::Field { .. }
                        | ExprKind::Error
                ) {
                    self.error(t.span, "syntax error, expected a variable");
                }
            }
            self.expect("=");
            let values = self.expr_list();
            return StmtKind::Assign { targets, values };
        }
        if !matches!(e.kind, ExprKind::Error) {
            self.error(
                e.span,
                "syntax error, expected a statement (a function call or an assignment)",
            );
        }
        StmtKind::Expr(e)
    }

    // ---------------------------------------------------------------- types

    fn type_params_opt(&mut self) -> Vec<TypeParamExpr> {
        let mut out = Vec::new();
        if !self.at("<") {
            return out;
        }
        self.advance();
        loop {
            let name = self.name();
            let constraint = if self.at("is") && self.at_ident() {
                self.advance();
                Some(self.base_type())
            } else {
                None
            };
            let missing = name.is_missing();
            out.push(TypeParamExpr { name, constraint });
            if missing || !self.eat(",") {
                break;
            }
        }
        self.close_angle();
        out
    }

    /// Expects a `>`; splits a `>>` token if needed.
    fn close_angle(&mut self) {
        if self.at(">>") {
            self.toks[self.pos].span.start += 1;
            return;
        }
        self.expect(">");
    }

    fn type_list_maybe_paren(&mut self) -> Vec<TypeExpr> {
        let paren = self.at("(") && !self.paren_starts_single_type();
        if paren {
            self.advance();
        }
        let mut list = vec![self.ty()];
        while self.eat(",") {
            list.push(self.ty());
        }
        if paren {
            self.expect(")");
        }
        list
    }

    /// Heuristic: never treat `(` as a list opener; `ty()` handles parens too, so
    /// a list in parens is parsed as list when a comma follows the first type.
    fn paren_starts_single_type(&self) -> bool {
        false
    }

    /// Return type list after `:`. With `lookahead`, stops at `, name :`.
    fn rets(&mut self, lookahead: bool) -> RetsExpr {
        let paren = self.at("(");
        if paren {
            self.advance();
            if self.eat(")") {
                return RetsExpr::default();
            }
        }
        let mut types = vec![self.ty()];
        loop {
            if !self.at(",") {
                break;
            }
            if lookahead
                && !paren
                && self.tok_at(1).kind == TokenKind::Ident
                && self.text_at(2) == ":"
            {
                break;
            }
            self.advance();
            types.push(self.ty());
        }
        let mut varargs = false;
        if self.at("...") {
            self.advance();
            varargs = true;
        }
        if paren {
            self.expect(")");
        }
        RetsExpr { types, varargs }
    }

    pub fn ty(&mut self) -> TypeExpr {
        let start = self.start();
        let first = if self.at("(") {
            self.advance();
            let t = self.ty();
            self.expect(")");
            t
        } else {
            self.base_type()
        };
        if !self.at("|") {
            return first;
        }
        let mut members = vec![first];
        while self.eat("|") {
            members.push(self.base_type());
        }
        TypeExpr {
            kind: TypeExprKind::Union(members),
            span: self.span_from(start),
        }
    }

    fn base_type(&mut self) -> TypeExpr {
        let start = self.start();
        if self.at_ident() {
            let mut names = vec![self.name()];
            while self.at(".") && self.tok_at(1).kind == TokenKind::Ident {
                self.advance();
                names.push(self.name());
            }
            let mut args = Vec::new();
            if self.at("<") {
                self.advance();
                loop {
                    args.push(self.ty());
                    if !self.eat(",") {
                        break;
                    }
                }
                self.close_angle();
            }
            return TypeExpr {
                kind: TypeExprKind::Nominal { names, args },
                span: self.span_from(start),
            };
        }
        match self.text() {
            "{" if self.tok().kind == TokenKind::Op => {
                self.advance();
                let first = self.ty();
                let kind = if self.at("}") {
                    TypeExprKind::Array(Box::new(first))
                } else if self.at(",") {
                    let mut items = vec![first];
                    while self.eat(",") {
                        items.push(self.ty());
                    }
                    TypeExprKind::Tuple(items)
                } else if self.eat(":") {
                    let v = self.ty();
                    TypeExprKind::Map(Box::new(first), Box::new(v))
                } else {
                    self.error_here("syntax error; did you forget a '}'?");
                    TypeExprKind::Error
                };
                self.expect("}");
                TypeExpr {
                    kind,
                    span: self.span_from(start),
                }
            }
            "function" if self.tok().kind == TokenKind::Keyword => {
                self.advance();
                let f = self.fn_type();
                TypeExpr {
                    kind: TypeExprKind::Function(Box::new(f)),
                    span: self.span_from(start),
                }
            }
            "nil" if self.tok().kind == TokenKind::Keyword => {
                self.advance();
                TypeExpr {
                    kind: TypeExprKind::Nil,
                    span: self.span_from(start),
                }
            }
            _ => {
                let msg = format!("expected a type but got {}", self.describe_current());
                self.error_here(msg);
                TypeExpr {
                    kind: TypeExprKind::Error,
                    span: Span { start, end: start },
                }
            }
        }
    }

    /// After `function` in a type.
    fn fn_type(&mut self) -> FnTypeExpr {
        let type_params = self.type_params_opt();
        if !self.at("(") {
            return FnTypeExpr {
                type_params,
                params: Vec::new(),
                varargs: None,
                rets: RetsExpr::default(),
                bare: true,
            };
        }
        self.advance();
        let mut params = Vec::new();
        let mut varargs = None;
        while !self.at(")") && !self.at_eof() {
            let before = self.pos;
            let mut name = None;
            let mut opt = false;
            if self.at_ident() && self.text_at(1) == "?" {
                name = Some(self.name());
                self.advance();
                opt = true;
                self.eat(":");
            } else if self.at_ident() && self.text_at(1) == ":" {
                name = Some(self.name());
                self.advance();
            } else if self.at("?") {
                self.advance();
                opt = true;
            } else if self.at("...") {
                self.advance();
                if self.eat(":") {
                    varargs = Some(self.ty());
                } else {
                    self.error_here(
                        "cannot have untyped '...' when declaring the type of an argument",
                    );
                }
                if !self.eat(",") {
                    break;
                }
                continue;
            }
            let ty = self.ty();
            if self.at("...") {
                self.advance();
                varargs = Some(ty);
            } else {
                params.push(ParamTypeExpr { name, ty, opt });
            }
            if !self.eat(",") || self.pos == before {
                break;
            }
        }
        self.expect(")");
        let rets = if self.eat(":") {
            self.rets(true)
        } else {
            RetsExpr::default()
        };
        FnTypeExpr {
            type_params,
            params,
            varargs,
            rets,
            bare: false,
        }
    }

    // ---------------------------------------------------------------- expressions

    fn expr_list(&mut self) -> Vec<Expr> {
        let mut list = vec![self.expr()];
        while self.eat(",") {
            list.push(self.expr());
        }
        list
    }

    pub fn expr(&mut self) -> Expr {
        self.subexpr(0)
    }

    fn binop(&self) -> Option<(BinOp, u8, u8)> {
        let t = self.tok();
        if t.kind != TokenKind::Op && t.kind != TokenKind::Keyword {
            return None;
        }
        use BinOp::*;
        Some(match self.text() {
            "or" => (Or, 1, 1),
            "and" => (And, 2, 2),
            "<" => (Lt, 3, 3),
            ">" => (Gt, 3, 3),
            "<=" => (Le, 3, 3),
            ">=" => (Ge, 3, 3),
            "~=" => (Ne, 3, 3),
            "==" => (Eq, 3, 3),
            "|" => (BOr, 4, 4),
            "~" => (BXor, 5, 5),
            "&" => (BAnd, 6, 6),
            "<<" => (Shl, 7, 7),
            ">>" => (Shr, 7, 7),
            ".." => (Concat, 9, 8),
            "+" => (Add, 10, 10),
            "-" => (Sub, 10, 10),
            "*" => (Mul, 11, 11),
            "/" => (Div, 11, 11),
            "//" => (IDiv, 11, 11),
            "%" => (Mod, 11, 11),
            "^" => (Pow, 14, 13),
            _ => return None,
        })
    }

    fn subexpr(&mut self, limit: u8) -> Expr {
        let start = self.start();
        let unop = match (self.tok().kind, self.text()) {
            (TokenKind::Keyword, "not") => Some(UnOp::Not),
            (TokenKind::Op, "-") => Some(UnOp::Neg),
            (TokenKind::Op, "#") => Some(UnOp::Len),
            (TokenKind::Op, "~") => Some(UnOp::BNot),
            _ => None,
        };
        let mut e = if let Some(op) = unop {
            self.advance();
            let operand = self.subexpr(12);
            Expr {
                kind: ExprKind::Unary {
                    op,
                    expr: Box::new(operand),
                },
                span: self.span_from(start),
            }
        } else {
            self.suffixed_expr()
        };
        while let Some((op, left, right)) = self.binop() {
            if left <= limit {
                break;
            }
            let op_tok = self.advance();
            let rhs = self.subexpr(right);
            e = Expr {
                kind: ExprKind::Binary {
                    op,
                    lhs: Box::new(e),
                    rhs: Box::new(rhs),
                    op_span: op_tok.span,
                },
                span: self.span_from(start),
            };
        }
        e
    }

    fn primary(&mut self) -> Expr {
        let start = self.start();
        let t = self.tok();
        let kind = match t.kind {
            TokenKind::Ident => ExprKind::Name(self.name()),
            TokenKind::String => {
                self.advance();
                ExprKind::Str(unquote(self.text_of(t)))
            }
            TokenKind::Integer => {
                self.advance();
                ExprKind::Integer
            }
            TokenKind::Float => {
                self.advance();
                ExprKind::Float
            }
            TokenKind::Keyword => match self.text() {
                "nil" => {
                    self.advance();
                    ExprKind::Nil
                }
                "true" => {
                    self.advance();
                    ExprKind::True
                }
                "false" => {
                    self.advance();
                    ExprKind::False
                }
                "function" => {
                    self.advance();
                    let f = self.func_body(start);
                    ExprKind::Function(Box::new(f))
                }
                _ => {
                    let msg = format!("syntax error, unexpected {}", self.describe_current());
                    self.error_here(msg);
                    return Expr::error(Span { start, end: start });
                }
            },
            TokenKind::Op => match self.text() {
                "(" => {
                    self.advance();
                    let inner = self.expr();
                    self.expect(")");
                    ExprKind::Paren(Box::new(inner))
                }
                "{" => self.table(),
                "..." => {
                    self.advance();
                    ExprKind::Varargs
                }
                _ => {
                    let msg = format!("syntax error, unexpected {}", self.describe_current());
                    self.error_here(msg);
                    return Expr::error(Span { start, end: start });
                }
            },
            TokenKind::Error => {
                self.advance();
                return Expr::error(t.span);
            }
            TokenKind::Eof => {
                self.error_here("syntax error, unexpected end of file");
                return Expr::error(Span { start, end: start });
            }
        };
        Expr {
            kind,
            span: self.span_from(start),
        }
    }

    fn suffixed_expr(&mut self) -> Expr {
        let start = self.start();
        let mut e = self.primary();
        loop {
            let prefix_ok = matches!(
                e.kind,
                ExprKind::Name(_)
                    | ExprKind::Paren(_)
                    | ExprKind::Index { .. }
                    | ExprKind::Field { .. }
                    | ExprKind::Call { .. }
                    | ExprKind::MethodCall { .. }
            );
            let t = self.tok();
            let txt = if t.kind == TokenKind::String {
                ""
            } else {
                self.text()
            };
            match (t.kind, txt) {
                (TokenKind::Op, ".") if prefix_ok => {
                    let dot = self.advance();
                    let name = if self.at_ident() {
                        self.name()
                    } else {
                        let msg = format!(
                            "syntax error, expected identifier but got {}",
                            self.describe_current()
                        );
                        self.error_here(msg);
                        Name {
                            text: String::new(),
                            span: Span {
                                start: dot.span.end,
                                end: dot.span.end,
                            },
                        }
                    };
                    e = Expr {
                        kind: ExprKind::Field {
                            obj: Box::new(e),
                            name,
                            dot: dot.span.start,
                        },
                        span: self.span_from(start),
                    };
                }
                (TokenKind::Op, ":") if prefix_ok => {
                    let colon = self.advance();
                    let name = if self.at_ident() {
                        self.name()
                    } else {
                        let msg = format!(
                            "syntax error, expected identifier but got {}",
                            self.describe_current()
                        );
                        self.error_here(msg);
                        Name {
                            text: String::new(),
                            span: Span {
                                start: colon.span.end,
                                end: colon.span.end,
                            },
                        }
                    };
                    let (args, args_span) = if self.at_call_args() {
                        self.call_args()
                    } else {
                        if !name.is_missing() {
                            self.error_here("expected a function call for a method");
                        }
                        (
                            Vec::new(),
                            Span {
                                start: self.prev_end(),
                                end: self.prev_end(),
                            },
                        )
                    };
                    e = Expr {
                        kind: ExprKind::MethodCall {
                            obj: Box::new(e),
                            name,
                            colon: colon.span.start,
                            args,
                            args_span,
                        },
                        span: self.span_from(start),
                    };
                }
                (TokenKind::Op, "(") if prefix_ok => {
                    if t.newline_before {
                        break; // ambiguous syntax: treat as new statement (like tl)
                    }
                    let (args, args_span) = self.call_args();
                    e = Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(e),
                            args,
                            args_span,
                        },
                        span: self.span_from(start),
                    };
                }
                (TokenKind::String, _) | (TokenKind::Op, "{") if prefix_ok => {
                    let (args, args_span) = self.call_args();
                    e = Expr {
                        kind: ExprKind::Call {
                            callee: Box::new(e),
                            args,
                            args_span,
                        },
                        span: self.span_from(start),
                    };
                }
                (TokenKind::Op, "[") if prefix_ok => {
                    self.advance();
                    let key = self.expr();
                    self.expect("]");
                    e = Expr {
                        kind: ExprKind::Index {
                            obj: Box::new(e),
                            key: Box::new(key),
                        },
                        span: self.span_from(start),
                    };
                }
                (TokenKind::Ident, "as") => {
                    self.advance();
                    let types = if self.at("(") {
                        self.advance();
                        let mut list = vec![self.ty()];
                        while self.eat(",") {
                            list.push(self.ty());
                        }
                        self.expect(")");
                        list
                    } else {
                        vec![self.ty()]
                    };
                    e = Expr {
                        kind: ExprKind::Cast {
                            expr: Box::new(e),
                            types,
                        },
                        span: self.span_from(start),
                    };
                }
                (TokenKind::Ident, "is") => {
                    self.advance();
                    let ty = self.ty();
                    e = Expr {
                        kind: ExprKind::Is {
                            expr: Box::new(e),
                            ty,
                        },
                        span: self.span_from(start),
                    };
                }
                _ => break,
            }
        }
        e
    }

    fn at_call_args(&self) -> bool {
        let t = self.tok();
        t.kind == TokenKind::String || (t.kind == TokenKind::Op && matches!(self.text(), "(" | "{"))
    }

    fn call_args(&mut self) -> (Vec<Expr>, Span) {
        let start = self.start();
        let t = self.tok();
        if t.kind == TokenKind::String {
            let e = self.primary();
            return (vec![e], self.span_from(start));
        }
        if self.at("{") {
            let ts = self.start();
            let kind = self.table();
            let e = Expr {
                kind,
                span: self.span_from(ts),
            };
            return (vec![e], self.span_from(start));
        }
        self.advance(); // (
        let mut args = Vec::new();
        if !self.at(")") {
            loop {
                if self.at(")") || self.at_eof() {
                    self.error_here("syntax error, expected an expression");
                    break;
                }
                args.push(self.expr());
                if !self.eat(",") {
                    break;
                }
            }
        }
        if !self.eat(")") {
            let msg = if self.at("=") {
                "syntax error, cannot perform an assignment here (did you mean '=='?)".to_string()
            } else {
                format!(
                    "syntax error, expected ')' but got {}",
                    self.describe_current()
                )
            };
            self.error_here(msg);
        }
        (args, self.span_from(start))
    }

    /// At `{`.
    fn table(&mut self) -> ExprKind {
        let open = self.start();
        self.advance();
        let mut items = Vec::new();
        while !self.at("}") && !self.at_eof() {
            let before = self.pos;
            if self.at("[") {
                self.advance();
                let key = self.expr();
                self.expect("]");
                self.expect("=");
                let value = self.expr();
                items.push(TableItem::Keyed { key, value });
            } else if self.at_ident() && self.text_at(1) == "=" {
                let name = self.name();
                self.advance();
                let value = self.expr();
                items.push(TableItem::Named {
                    name,
                    ty: None,
                    value,
                });
            } else if self.at_ident() && self.text_at(1) == ":" {
                // try `name: type = value`, else backtrack (e.g. `{ a:m() }`)
                let save_pos = self.pos;
                let save_err = self.errors.len();
                let name = self.name();
                self.advance();
                let ty = self.ty();
                if self.errors.len() == save_err && self.at("=") {
                    self.advance();
                    let value = self.expr();
                    items.push(TableItem::Named {
                        name,
                        ty: Some(ty),
                        value,
                    });
                } else {
                    self.pos = save_pos;
                    self.errors.truncate(save_err);
                    items.push(TableItem::Positional(self.expr()));
                }
            } else {
                items.push(TableItem::Positional(self.expr()));
            }
            if self.eat(",") || self.eat(";") {
                continue;
            }
            if self.at("}") {
                break;
            }
            self.error_here("syntax error, expected one of: '}', ','");
            if self.pos == before || !self.tok().newline_before {
                break;
            }
        }
        self.expect_closing("}", "{", open);
        ExprKind::Table(items)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ok(src: &str) -> Block {
        let r = parse(src);
        assert!(r.errors.is_empty(), "unexpected errors: {:?}", r.errors);
        r.block
    }

    #[test]
    fn parses_declarations() {
        ok(r#"
local record Point<T> is Shape, {T}
   where self.kind == "point"
   x: number
   type Alias = string | integer
   enum Kind "a" "b" end
   record Inner
      v: {string: {integer}}
   end
   new: function(x: number, y?: number): Point<T>
   metamethod __add: function(Point<T>, Point<T>): Point<T>
   ["weird key"]: integer
   f: function(...: any): (integer, string...)
end
local type F = function<A>(A, ? string, integer...): A...
global type G = require("foo").Bar
local x <const>, y: integer, string = 1, "s"
local function f<T>(a: T, b?: integer, ...: string): T, string
   return a, "x"
end
function Point.new(x: number): Point
   return { x = x }
end
function Point:len(): number return self.x end
local t: {Point<Map<string, integer>>} = {}
local v = a as integer
if x is string and not y then end
"#);
    }

    #[test]
    fn parses_expressions() {
        ok(r#"
local a = -x ^ 2 .. "s" .. t[1]:m{1, 2}.f"str"
local b = { 1, 2, x = 3, [4] = 5; y: integer = 6, a:b() }
for i = 1, 10, 2 do print(i) end
for k, v in pairs(t) do end
repeat local z = 1 until z > 0
goto done
::done::
"#);
    }

    #[test]
    fn recovers_from_incomplete_member_access() {
        let r = parse("local p = {}\nlocal y = p.\n");
        assert!(!r.errors.is_empty());
        assert!(r.block.stmts.len() >= 2);
    }

    #[test]
    fn splits_shift_in_generics() {
        ok("local x: Foo<Bar<integer>> = nil");
    }
}
