//! Contracts: `lh::*` attributes read from Charon's output, parsed with `syn` into the spec
//! expression language, and handed to `rust/elpi/lh_rs_spec.elpi` as `e.*` terms.

use crate::charon;
use crate::diag::Diagnostic;
use crate::jterm;
use serde_json::Value;
use syn::spanned::Spanned;
use syn::{BinOp, Expr, Lit, Pat, UnOp};

/// A contract clause, in source text.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Clause {
    Requires(String),
    Ensures(String),
    RequiresLean(String),
    EnsuresLean(String),
}

impl Clause {
    pub fn attr(&self) -> &'static str {
        match self {
            Clause::Requires(_) => "lh::requires",
            Clause::Ensures(_) => "lh::ensures",
            Clause::RequiresLean(_) => "lh::requires_lean",
            Clause::EnsuresLean(_) => "lh::ensures_lean",
        }
    }
    pub fn text(&self) -> &str {
        match self {
            Clause::Requires(s)
            | Clause::Ensures(s)
            | Clause::RequiresLean(s)
            | Clause::EnsuresLean(s) => s,
        }
    }
    pub fn is_lean(&self) -> bool {
        matches!(self, Clause::RequiresLean(_) | Clause::EnsuresLean(_))
    }
}

/// The contract of one function, with what the spec translator needs to know about it.
#[derive(Debug, Clone)]
pub struct FnSpec {
    /// `crate::f`.
    pub func: String,
    /// `file:line:col` of the function.
    pub span: String,
    /// Parameter names (Charon's locals 1..=arg_count) and types (Charon `Ty`).
    pub params: Vec<(String, Value)>,
    pub ret: Value,
    pub clauses: Vec<Clause>,
    /// The parameters' types as Lean `ArgTy` terms, for the precondition's typing conjunct.
    pub tys: Vec<String>,
    /// Charon marks the item's span as generated from a macro (`generated_from_span`).
    pub from_macro: bool,
}

/// Contracts read from Charon's output (decisions#Contracts reach Charon as registered tool
/// attributes): `Unknown { path: "lh::…", args }`, matched by path, never by position.
// @tg: implements:: [[openspec:rs-contracts#Specs read from Charon's output]]
pub fn collect(llbc: &Value) -> Vec<FnSpec> {
    let files = charon::files(llbc);
    let decls = llbc
        .pointer("/translated/fun_decls")
        .and_then(Value::as_array);
    let mut out = Vec::new();
    for d in decls.into_iter().flatten() {
        let d = d.get("Ok").unwrap_or(d);
        let Some(meta) = d.get("item_meta") else {
            continue;
        };
        if meta.get("is_local") != Some(&Value::Bool(true)) {
            continue;
        }
        let attrs = meta
            .pointer("/attr_info/attributes")
            .and_then(Value::as_array);
        let mut clauses = Vec::new();
        for a in attrs.into_iter().flatten() {
            let Some(u) = a.get("Unknown") else { continue };
            let path = u.get("path").and_then(Value::as_str).unwrap_or("");
            let args = u
                .get("args")
                .and_then(Value::as_str)
                .unwrap_or("")
                .to_string();
            let c = match path {
                "lh::requires" => Clause::Requires(args),
                "lh::ensures" => Clause::Ensures(args),
                "lh::requires_lean" => Clause::RequiresLean(lean_text(&args)),
                "lh::ensures_lean" => Clause::EnsuresLean(lean_text(&args)),
                _ => continue,
            };
            clauses.push(c);
        }
        if clauses.is_empty() {
            continue;
        }
        // Preconditions first; within a kind, source order.
        clauses.sort_by_key(|c| matches!(c, Clause::Ensures(_) | Clause::EnsuresLean(_)));
        let func = meta
            .get("name")
            .map(charon::path)
            .unwrap_or_default()
            .join("::");
        let span = meta
            .get("span")
            .map(|s| raw_span(s, &files))
            .unwrap_or_else(|| "?".into());
        let locals = d.pointer("/body/Structured/locals");
        let argc = locals
            .and_then(|l| l.get("arg_count"))
            .and_then(Value::as_u64)
            .unwrap_or(0) as usize;
        let names: Vec<String> = locals
            .and_then(|l| l.get("locals"))
            .and_then(Value::as_array)
            .map(|ls| {
                ls.iter()
                    .skip(1)
                    .take(argc)
                    .enumerate()
                    .map(|(i, l)| {
                        l.get("name")
                            .and_then(Value::as_str)
                            .map(str::to_string)
                            .unwrap_or(format!("_arg{}", i + 1))
                    })
                    .collect()
            })
            .unwrap_or_default();
        let inputs = d
            .pointer("/signature/inputs")
            .and_then(Value::as_array)
            .cloned()
            .unwrap_or_default();
        let types = llbc
            .pointer("/translated/type_decls")
            .and_then(Value::as_array)
            .cloned()
            .unwrap_or_default();
        let tys = inputs.iter().map(|t| arg_ty(t, &types)).collect();
        let params = names.into_iter().zip(inputs).collect();
        let ret = d
            .pointer("/signature/output")
            .cloned()
            .unwrap_or(Value::Null);
        let from_macro = meta
            .get("span")
            .map(|s| s.get("Untagged").unwrap_or(s))
            .and_then(|s| s.get("generated_from_span"))
            .is_some_and(|g| !g.is_null());
        out.push(FnSpec {
            func,
            span,
            params,
            ret,
            clauses,
            tys,
            from_macro,
        });
    }
    out
}

fn raw_span(s: &Value, files: &[(u64, String)]) -> String {
    let s = s.get("Untagged").unwrap_or(s);
    let d = s.get("data").unwrap_or(s);
    let f = d.get("file_id").and_then(Value::as_u64).unwrap_or(0);
    let l = d.pointer("/beg/line").and_then(Value::as_u64).unwrap_or(0);
    let c = d.pointer("/beg/col").and_then(Value::as_u64).unwrap_or(0);
    charon::span(files, &format!("{f}:{l}:{c}"))
}

/// The text of a `_lean` attribute's string literal (its args are the literal as written).
fn lean_text(args: &str) -> String {
    match syn::parse_str::<syn::LitStr>(args.trim()) {
        Ok(l) => l.value(),
        Err(_) => args.to_string(),
    }
}

/// A spec error: the attribute, the column in its text and the message.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SpecError {
    pub column: usize,
    pub message: String,
}

/// A spec expression, as `syn` parsed it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum E {
    Int(String),
    Bool(bool),
    Var(String),
    Result,
    Old(Box<E>),
    Deref(Box<E>),
    Len(Box<E>),
    Index(Box<E>, Box<E>),
    Bin(&'static str, Box<E>, Box<E>),
    Un(&'static str, Box<E>),
    /// `forall`/`exists`, the variable and its Rust integer type.
    Quant(&'static str, String, String, Box<E>),
    /// `u32::MAX` and the like.
    Const(String, String),
}

/// Parses one `requires`/`ensures` expression: Rust syntax plus `==>`, `old(e)`, `result`,
/// `forall(|x: T| e)` and `exists(|x: T| e)`.
// @tg: implements:: [[openspec:rs-contracts#Spec expression language]]
pub fn parse(text: &str, params: &[String], ensures: bool) -> Result<E, SpecError> {
    // `==>` is not Rust: it becomes `>>=` (same width, so columns stay right), which is
    // right-associative and binds loosest, as implication should.
    let src = text.replace("==>", ">>=");
    let e: Expr = syn::parse_str(&src).map_err(|err| SpecError {
        column: err.span().start().column + 1,
        message: format!("not a spec expression: {err}"),
    })?;
    let mut cx = Cx {
        params,
        ensures,
        bound: Vec::new(),
    };
    cx.expr(&e)
}

struct Cx<'a> {
    params: &'a [String],
    ensures: bool,
    bound: Vec<String>,
}

const INT_TYPES: &[&str] = &[
    "i8", "i16", "i32", "i64", "i128", "isize", "u8", "u16", "u32", "u64", "u128", "usize",
];

fn q(s: &str) -> String {
    format!("\"{}\"", s.replace('\\', "\\\\").replace('"', "\\\""))
}

fn bx(e: E) -> Box<E> {
    Box::new(e)
}

impl Cx<'_> {
    fn err<T>(&self, at: &impl Spanned, message: String) -> Result<T, SpecError> {
        Err(SpecError {
            column: at.span().start().column + 1,
            message,
        })
    }

    fn expr(&mut self, e: &Expr) -> Result<E, SpecError> {
        match e {
            Expr::Paren(p) => self.expr(&p.expr),
            Expr::Group(g) => self.expr(&g.expr),
            Expr::Lit(l) => match &l.lit {
                Lit::Int(i) => Ok(E::Int(i.base10_digits().to_string())),
                Lit::Bool(b) => Ok(E::Bool(b.value)),
                _ => self.err(
                    e,
                    "only integer and boolean literals are in the spec language".into(),
                ),
            },
            Expr::Path(p) => {
                let segs: Vec<String> = p
                    .path
                    .segments
                    .iter()
                    .map(|s| s.ident.to_string())
                    .collect();
                match segs.as_slice() {
                    [x] if x == "result" => {
                        if self.ensures {
                            Ok(E::Result)
                        } else {
                            self.err(e, "result is only in lh::ensures".into())
                        }
                    }
                    [x] if self.bound.contains(x) || self.params.contains(x) => {
                        Ok(E::Var(x.clone()))
                    }
                    [x] => self.err(
                        e,
                        format!(
                            "unknown name {x} in {}; the parameters are {}",
                            if self.ensures {
                                "lh::ensures"
                            } else {
                                "lh::requires"
                            },
                            self.params.join(", ")
                        ),
                    ),
                    [t, k] if INT_TYPES.contains(&t.as_str()) && (k == "MAX" || k == "MIN") => {
                        Ok(E::Const(t.clone(), k.clone()))
                    }
                    _ => self.err(e, format!("unknown path {}", segs.join("::"))),
                }
            }
            Expr::Unary(u) => {
                let a = bx(self.expr(&u.expr)?);
                match u.op {
                    UnOp::Deref(_) => Ok(E::Deref(a)),
                    UnOp::Not(_) => Ok(E::Un("!", a)),
                    UnOp::Neg(_) => Ok(E::Un("-", a)),
                    _ => self.err(e, "unsupported unary operator".into()),
                }
            }
            Expr::Binary(b) => {
                let op = match b.op {
                    BinOp::Add(_) => "+",
                    BinOp::Sub(_) => "-",
                    BinOp::Mul(_) => "*",
                    BinOp::Div(_) => "/",
                    BinOp::Rem(_) => "%",
                    BinOp::Lt(_) => "<",
                    BinOp::Le(_) => "<=",
                    BinOp::Gt(_) => ">",
                    BinOp::Ge(_) => ">=",
                    BinOp::Eq(_) => "==",
                    BinOp::Ne(_) => "!=",
                    BinOp::And(_) => "&&",
                    BinOp::Or(_) => "||",
                    BinOp::ShrAssign(_) => "==>",
                    _ => return self.err(e, "unsupported binary operator".into()),
                };
                Ok(E::Bin(
                    op,
                    bx(self.expr(&b.left)?),
                    bx(self.expr(&b.right)?),
                ))
            }
            Expr::MethodCall(m) if m.method == "len" && m.args.is_empty() => {
                Ok(E::Len(bx(self.expr(&m.receiver)?)))
            }
            Expr::Index(i) => Ok(E::Index(bx(self.expr(&i.expr)?), bx(self.expr(&i.index)?))),
            Expr::Call(c) => {
                let Expr::Path(f) = &*c.func else {
                    return self.err(e, "unsupported call".into());
                };
                let name = f
                    .path
                    .segments
                    .iter()
                    .map(|s| s.ident.to_string())
                    .collect::<Vec<_>>()
                    .join("::");
                match (name.as_str(), c.args.len()) {
                    ("old", 1) if self.ensures => Ok(E::Old(bx(self.expr(&c.args[0])?))),
                    ("old", 1) => self.err(e, "old(…) is only in lh::ensures".into()),
                    ("forall", 1) => self.quant("forall", &c.args[0]),
                    ("exists", 1) => self.quant("exists", &c.args[0]),
                    _ => self.err(e, format!("unsupported call {name}")),
                }
            }
            _ => self.err(e, "not in the spec language".into()),
        }
    }

    fn quant(&mut self, which: &'static str, arg: &Expr) -> Result<E, SpecError> {
        let Expr::Closure(c) = arg else {
            return self.err(arg, format!("{which} takes a closure |x: T| e"));
        };
        let [Pat::Type(pt)] = c.inputs.iter().collect::<Vec<_>>().as_slice() else {
            return self.err(arg, format!("{which} binds exactly one typed variable"));
        };
        let Pat::Ident(id) = &*pt.pat else {
            return self.err(arg, "the bound variable must be a name".into());
        };
        let syn::Type::Path(tp) = &*pt.ty else {
            return self.err(arg, "the bound variable needs an integer type".into());
        };
        let ty = tp
            .path
            .segments
            .iter()
            .map(|s| s.ident.to_string())
            .collect::<Vec<_>>()
            .join("::");
        if !INT_TYPES.contains(&ty.as_str()) {
            return self.err(
                arg,
                format!("{which} ranges over an integer type, not {ty}"),
            );
        }
        let v = id.ident.to_string();
        self.bound.push(v.clone());
        let body = self.expr(&c.body);
        self.bound.pop();
        Ok(E::Quant(which, v, ty, bx(body?)))
    }
}

/// The `e.*` term of an expression, for `rust/elpi/lh_rs_spec.elpi`.
pub fn elpi(e: &E) -> String {
    match e {
        E::Int(d) => format!("(e.int {})", q(d)),
        E::Bool(b) => format!("(e.bool {})", q(if *b { "true" } else { "false" })),
        E::Var(x) => format!("(e.var {})", q(x)),
        E::Result => "e.result".into(),
        E::Old(a) => format!("(e.old {})", elpi(a)),
        E::Deref(a) => format!("(e.deref {})", elpi(a)),
        E::Len(a) => format!("(e.len {})", elpi(a)),
        E::Index(a, b) => format!("(e.index {} {})", elpi(a), elpi(b)),
        E::Bin(op, a, b) => format!("(e.bin {} {} {})", q(op), elpi(a), elpi(b)),
        E::Un(op, a) => format!("(e.un {} {})", q(op), elpi(a)),
        E::Quant(w, v, t, b) => format!("(e.{w} {} {} {})", q(v), q(t), elpi(b)),
        E::Const(t, k) => format!("(e.const {} {})", q(t), q(k)),
    }
}

/// Whether an expression is a condition (`bool`) rather than a number.
fn is_bool(e: &E) -> bool {
    match e {
        E::Bool(_) => true,
        E::Bin(op, _, _) => matches!(
            *op,
            "&&" | "||" | "==>" | "<" | "<=" | ">" | ">=" | "==" | "!="
        ),
        E::Un("!", _) => true,
        _ => false,
    }
}

/// What the spec evaluators know of a parameter or result type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Kind {
    /// An integer type (`u32`, `i32`, …).
    Int(String),
    Bool,
    /// `&[T]` of an integer type.
    Slice(String),
    /// `&T` of an integer type.
    Shr(String),
    /// `&mut T` of an integer type.
    Mut(String),
    Unit,
    Other,
}

/// The kind of a Charon `Ty`.
pub fn kind(ty: &Value) -> Kind {
    let ty = ty.get("Untagged").unwrap_or(ty);
    let int = |t: &Value| -> Option<String> {
        let t = t.get("Untagged").unwrap_or(t);
        let i = t.pointer("/Scalar/Integer")?;
        let n = i.get("Signed").or_else(|| i.get("Unsigned"))?.as_str()?;
        Some(n.to_lowercase())
    };
    if let Some(i) = int(ty) {
        return Kind::Int(i);
    }
    if ty.pointer("/Scalar") == Some(&Value::String("Bool".into())) {
        return Kind::Bool;
    }
    if let Some(r) = ty.get("Ref").and_then(Value::as_array) {
        let inner = r.get(1).map(|t| t.get("Untagged").unwrap_or(t));
        let mutable = r.get(2).and_then(Value::as_str) == Some("Mut");
        if let Some(inner) = inner {
            if let Some(i) = int(inner) {
                return if mutable { Kind::Mut(i) } else { Kind::Shr(i) };
            }
            if !mutable && let Some(e) = inner.pointer("/Slice/0").and_then(int) {
                return Kind::Slice(e);
            }
        }
    }
    if ty.pointer("/Adt/builtin") == Some(&Value::String("Tuple".into()))
        && ty
            .pointer("/Adt/generics/types")
            .and_then(Value::as_array)
            .is_some_and(Vec::is_empty)
    {
        return Kind::Unit;
    }
    Kind::Other
}

impl Kind {
    pub fn name(&self) -> String {
        match self {
            Kind::Int(t) => format!("int {t}"),
            Kind::Bool => "bool".into(),
            Kind::Slice(t) => format!("slice {t}"),
            Kind::Shr(t) => format!("shr {t}"),
            Kind::Mut(t) => format!("mut {t}"),
            Kind::Unit => "unit".into(),
            Kind::Other => "other".into(),
        }
    }
}

/// The Rust evaluator of a quantifier-free clause (spec conformance): numbers are
/// `Option<i128>`, with `None` for an element read outside its slice, which makes its comparison
/// false, as in the Lean (`Val.nth` is `none`). Division rounds toward zero, by zero gives 0
/// (`Int.tdiv`), and `%` by zero gives the dividend (`Int.tmod`). In `ensures`, `x` is the entry
/// value of an integer parameter and `fin_x` the final value behind `&mut x`; in `requires` every
/// parameter is its entry value.
fn rust(e: &E, post: bool, f: &FnSpec) -> String {
    let n = |e: &E| rust(e, post, f);
    let kind_of = |x: &str| f.params.iter().find(|(p, _)| p == x).map(|(_, t)| kind(t));
    match e {
        E::Int(d) => format!("Some({d}i128)"),
        E::Bool(b) => format!("{b}"),
        E::Const(t, k) => format!("Some({t}::{k} as i128)"),
        E::Var(x) if kind_of(x) == Some(Kind::Bool) => x.clone(),
        E::Var(x) => format!("Some({x})"),
        E::Result if kind(&f.ret) == Kind::Bool => "result".into(),
        E::Result => "Some(result)".into(),
        E::Old(a) => rust(a, false, f),
        E::Deref(a) => match &**a {
            E::Var(x) if post && matches!(kind_of(x), Some(Kind::Mut(_))) => {
                format!("Some(fin_{x})")
            }
            other => n(other),
        },
        E::Len(a) => match &**a {
            E::Var(x) => format!("Some({x}.len() as i128)"),
            _ => "None".into(),
        },
        E::Index(a, b) => match &**a {
            E::Var(x) => format!(
                "{}.and_then(|i| usize::try_from(i).ok()).and_then(|i| {x}.get(i).copied())",
                n(b)
            ),
            _ => "None".into(),
        },
        E::Bin(op, a, b) if is_bool(e) => match *op {
            "&&" => format!("({} && {})", n(a), n(b)),
            "||" => format!("({} || {})", n(a), n(b)),
            "==>" => format!("(!{} || {})", n(a), n(b)),
            _ if is_bool(a) => format!("({} {op} {})", n(a), n(b)),
            _ => format!("cmp({}, {}, |a, b| a {op} b)", n(a), n(b)),
        },
        E::Bin(op, a, b) => {
            let g = match *op {
                "/" => "|a, b| if b == 0 { 0 } else { a / b }",
                "%" => "|a, b| if b == 0 { a } else { a % b }",
                "+" => "|a, b| a + b",
                "-" => "|a, b| a - b",
                _ => "|a, b| a * b",
            };
            format!("arith({}, {}, {g})", n(a), n(b))
        }
        E::Un("!", a) => format!("(!{})", n(a)),
        E::Un(_, a) => format!("{}.map(|a: i128| -a)", n(a)),
        E::Quant(..) => "false".into(),
    }
}

fn quantified(e: &E) -> bool {
    match e {
        E::Quant(..) => true,
        E::Old(a) | E::Deref(a) | E::Len(a) | E::Un(_, a) => quantified(a),
        E::Index(a, b) | E::Bin(_, a, b) => quantified(a) || quantified(b),
        _ => false,
    }
}

/// A clause that spec conformance checks: its index, whether it is a postcondition, and its
/// Rust evaluator.
#[derive(Debug, Clone)]
pub struct Checked {
    pub index: usize,
    pub post: bool,
    pub rust: String,
}

/// The checked clauses of a function: quantifier-free, not `_lean`, and over parameters of the
/// kinds the evaluators read (integers, `bool`, `&[int]`, `&int`, `&mut int`).
pub fn checked(f: &FnSpec) -> Vec<Checked> {
    let ok = f.params.iter().all(|(_, t)| kind(t) != Kind::Other)
        && matches!(kind(&f.ret), Kind::Int(_) | Kind::Bool | Kind::Unit);
    if !ok {
        return Vec::new();
    }
    let names: Vec<String> = f.params.iter().map(|(n, _)| n.clone()).collect();
    let mut out = Vec::new();
    for (index, c) in f.clauses.iter().enumerate() {
        let (text, post) = match c {
            Clause::Requires(t) => (t, false),
            Clause::Ensures(t) => (t, true),
            _ => continue,
        };
        if let Ok(e) = parse(text, &names, post)
            && !quantified(&e)
        {
            out.push(Checked {
                index,
                post,
                rust: rust(&e, post, f),
            });
        }
    }
    out
}

/// Whether a clause is checked by spec conformance.
pub fn checkable(f: &FnSpec, index: usize) -> bool {
    checked(f).iter().any(|c| c.index == index)
}

/// The Rust parameters of a function's evaluators.
fn eval_params(f: &FnSpec, post: bool) -> String {
    let mut ps = Vec::new();
    for (n, t) in &f.params {
        match kind(t) {
            Kind::Bool => ps.push(format!("{n}: bool")),
            Kind::Slice(_) => ps.push(format!("{n}: &[i128]")),
            Kind::Mut(_) => {
                ps.push(format!("{n}: i128"));
                if post {
                    ps.push(format!("fin_{n}: i128"));
                }
            }
            _ => ps.push(format!("{n}: i128")),
        }
    }
    if post {
        match kind(&f.ret) {
            Kind::Bool => ps.push("result: bool".into()),
            Kind::Int(_) => ps.push("result: i128".into()),
            _ => {}
        }
    }
    ps.join(", ")
}

/// `spec_eval.rs`: one function per checked clause, `<f>__<index>`, for the conformance runner.
pub fn eval_file(specs: &[FnSpec]) -> String {
    let mut s = String::from(
        "// GENERATED by `cargo lh translate`: Rust evaluators of the quantifier-free contracts, for\n\
         // spec conformance (rust/tests/conformance/run.py). Spec arithmetic is on i128.\n\
         #![allow(unused, clippy::all)]\n\n\
         fn cmp(a: Option<i128>, b: Option<i128>, f: impl Fn(i128, i128) -> bool) -> bool {\n    \
         matches!((a, b), (Some(a), Some(b)) if f(a, b))\n}\n\n\
         fn arith(a: Option<i128>, b: Option<i128>, f: impl Fn(i128, i128) -> i128) -> Option<i128> {\n    \
         Some(f(a?, b?))\n}\n",
    );
    for f in specs {
        let short = f.func.rsplit("::").next().unwrap_or(&f.func);
        for c in checked(f) {
            s.push_str(&format!(
                "\n/// `{}({})`\npub fn {short}__{}({}) -> bool {{\n    {}\n}}\n",
                f.clauses[c.index].attr(),
                f.clauses[c.index].text(),
                c.index,
                eval_params(f, c.post),
                c.rust
            ));
        }
    }
    s
}

/// `Check.lean`: each checked clause alone as a `Spec`, `<f>.check<index>`, which spec
/// conformance evaluates with `decide` against the Rust evaluator `<f>__<index>`.
pub fn check_file(krate: &str, checks: &[(String, usize, String, String)]) -> String {
    let mut s = format!(
        "-- GENERATED by `cargo lh translate`: the checked clauses of the contracts, one `Spec` each,\n\
         -- for spec conformance; each is a conjunct of the function's `<f>.spec`. Do not edit.\n\
         import LambdaHoareRust\n\nnamespace LambdaHoare.Rust.Out.{krate}\n\
         open LambdaHoare.Rust LambdaHoare.Rust.Llbc\n\
         -- A clause binds every argument's pattern variables, used or not.\n\
         set_option linter.unusedVariables false\n"
    );
    for (f, i, pre, post) in checks {
        let short = f.rsplit("::").next().unwrap_or(f);
        s.push_str(&format!(
            "\n@[reducible] def {short}.check{i} : LambdaHoare.Rust.Spec where\n  pre := {pre}\n  post := {post}\n"
        ));
    }
    s.push_str(&format!("\nend LambdaHoare.Rust.Out.{krate}\n"));
    s
}

/// `specs.json`: per function, its parameter kinds, its result kind and its clauses, with the
/// ones spec conformance checks.
pub fn specs_json(specs: &[FnSpec]) -> String {
    let mut m = serde_json::Map::new();
    for f in specs {
        let short = f.func.rsplit("::").next().unwrap_or(&f.func).to_string();
        let checked: Vec<usize> = checked(f).iter().map(|c| c.index).collect();
        let clauses: Vec<Value> = f
            .clauses
            .iter()
            .enumerate()
            .map(|(i, c)| {
                serde_json::json!({"attr": c.attr(), "text": c.text(), "post": matches!(c, Clause::Ensures(_) | Clause::EnsuresLean(_)), "checked": checked.contains(&i)})
            })
            .collect();
        let params: Vec<Value> = f
            .params
            .iter()
            .map(|(n, t)| serde_json::json!({"name": n, "kind": kind(t).name()}))
            .collect();
        m.insert(
            short,
            serde_json::json!({"path": f.func, "params": params, "ret": kind(&f.ret).name(), "clauses": clauses}),
        );
    }
    serde_json::to_string_pretty(&Value::Object(m)).unwrap_or_default()
}

/// The `lh.rs.in.spec` fact of a function, or the diagnostics of its clauses.
pub fn input(f: &FnSpec) -> Result<String, Vec<Diagnostic>> {
    if f.from_macro {
        return Err(vec![Diagnostic {
            stage: "spec".into(),
            func: f.func.clone(),
            span: f.span.clone(),
            charon_ctor: None,
            rule: Some(f.clauses[0].attr().into()),
            message: "specs on macro-generated items are not supported".into(),
            doc: "rust/docs/contracts.md#errors".into(),
        }]);
    }
    let names: Vec<String> = f.params.iter().map(|(n, _)| n.clone()).collect();
    let mut clauses = Vec::new();
    let mut diags = Vec::new();
    for c in &f.clauses {
        match c {
            Clause::RequiresLean(t) => clauses.push(format!("sp.requires-lean {}", q(t))),
            Clause::EnsuresLean(t) => clauses.push(format!("sp.ensures-lean {}", q(t))),
            Clause::Requires(t) | Clause::Ensures(t) => {
                let ens = matches!(c, Clause::Ensures(_));
                match parse(t, &names, ens) {
                    Ok(e) => clauses.push(format!(
                        "sp.{} {}",
                        if ens { "ensures" } else { "requires" },
                        elpi(&e)
                    )),
                    Err(err) => diags.push(Diagnostic {
                        stage: "spec".into(),
                        func: f.func.clone(),
                        span: format!("{} ({}, column {})", f.span, c.attr(), err.column),
                        charon_ctor: None,
                        rule: Some(c.attr().into()),
                        message: err.message,
                        doc: "rust/docs/contracts.md#errors".into(),
                    }),
                }
            }
        }
    }
    if !diags.is_empty() {
        return Err(diags);
    }
    let params: Vec<String> = f
        .params
        .iter()
        .map(|(n, t)| format!("sp.param {} {}", q(n), jterm::term(t)))
        .collect();
    Ok(format!(
        "lh.rs.in.spec {} [{}] {} [{}].\n",
        q(&f.func),
        params.join(", "),
        jterm::term(&f.ret),
        clauses.join(", ")
    ))
}

/// A parameter's Lean `ArgTy` (decisions#Generated preconditions carry the argument types): how it
/// is passed, and the type of its value (behind `&`/`&mut`).
// @tg: implements:: [[openspec:rs-contracts#Preconditions carry the argument types]]
pub fn arg_ty(ty: &Value, types: &[Value]) -> String {
    let ty = ty.get("Untagged").unwrap_or(ty);
    if let Some(r) = ty.get("Ref").and_then(Value::as_array) {
        let inner = r.get(1).unwrap_or(&Value::Null);
        let mutable = r.get(2).and_then(Value::as_str) == Some("Mut");
        let kind = if mutable { "mut" } else { "shr" };
        return format!("(.{kind} {})", lean_ty(inner, types, 4));
    }
    format!("(.val {})", lean_ty(ty, types, 4))
}

/// A Charon type as a Lean `Ty`: integers, `bool`, `()`, slices, and structs and enums (through
/// their declarations, `depth` levels deep); `.any` for every other type.
fn lean_ty(ty: &Value, types: &[Value], depth: usize) -> String {
    let ty = ty.get("Untagged").unwrap_or(ty);
    if let Some(i) = ty.pointer("/Scalar/Integer")
        && let Some(n) = i
            .get("Signed")
            .or_else(|| i.get("Unsigned"))
            .and_then(Value::as_str)
    {
        return format!("(.int .{})", n.to_lowercase());
    }
    if ty.pointer("/Scalar") == Some(&Value::String("Bool".into())) {
        return ".bool".into();
    }
    if let Some(e) = ty.pointer("/Slice/0") {
        return format!("(.slice {})", lean_ty(e, types, depth));
    }
    if let Some(a) = ty.get("Adt") {
        if a.get("builtin") == Some(&Value::String("Tuple".into())) {
            let empty = a
                .pointer("/generics/types")
                .and_then(Value::as_array)
                .is_some_and(Vec::is_empty);
            return if empty { ".unit".into() } else { ".any".into() };
        }
        if depth == 0 || !a.get("builtin").is_none_or(Value::is_null) {
            return ".any".into();
        }
        let id = a.get("id").and_then(Value::as_u64);
        let decl = types.iter().filter_map(|d| {
            let d = d.get("Ok").unwrap_or(d);
            (d.get("def_id").and_then(Value::as_u64) == id).then_some(d)
        });
        if let Some(d) = decl.into_iter().next() {
            let field = |f: &Value| lean_ty(f.get("ty").unwrap_or(&Value::Null), types, depth - 1);
            let fields = |fs: &Value| {
                let fs: Vec<String> = fs.as_array().into_iter().flatten().map(field).collect();
                // A bare `[]` does not parse after the export's notations.
                if fs.is_empty() {
                    "List.nil".to_string()
                } else {
                    format!("[{}]", fs.join(", "))
                }
            };
            if let Some(fs) = d.pointer("/kind/Struct") {
                return format!("(.adt [{}])", fields(fs));
            }
            if let Some(vs) = d.pointer("/kind/Enum").and_then(Value::as_array) {
                let vs: Vec<String> = vs
                    .iter()
                    .map(|v| fields(v.get("fields").unwrap_or(&Value::Null)))
                    .collect();
                return format!("(.adt [{}])", vs.join(", "));
            }
        }
    }
    ".any".into()
}

/// The generated Lean file of a function's spec.
pub fn spec_file(krate: &str, f: &FnSpec, pre: &str, post: &str) -> String {
    let short = f.func.rsplit("::").next().unwrap_or(&f.func);
    let src: Vec<String> = f
        .clauses
        .iter()
        .map(|c| format!("  {}({})", c.attr(), c.text()))
        .collect();
    format!(
        "-- GENERATED by `cargo lh translate` from the contract of `{func}`; do not edit.\n\
         -- UNTRUSTED, and part of what a theorem about `{func}` states: review it against the source.\n\
         import LambdaHoareRust\n\n\
         namespace LambdaHoare.Rust.Out.{krate}\n\
         open LambdaHoare.Rust LambdaHoare.Rust.Llbc\n\
         -- The patterns bind every argument's variables, used or not.\n\
         set_option linter.unusedVariables false\n\n\
         /-- The contract of `{func}`, from\n{src}\n-/\n\
         @[reducible] def {short}.spec : LambdaHoare.Rust.Spec where\n  pre := fun args => ArgsTy args {tys} ∧\n    ({pre}) args\n  post := {post}\n\n\
         end LambdaHoare.Rust.Out.{krate}\n",
        func = f.func,
        src = src.join("\n"),
        tys = if f.tys.is_empty() {
            "List.nil".to_string()
        } else {
            format!("[{}]", f.tys.join(", "))
        },
    )
}

#[cfg(test)]
mod tests {
    use super::parse;

    fn ps() -> Vec<String> {
        vec!["xs".into(), "i".into()]
    }

    // @tg: verifies:: [[openspec:rs-contracts#Spec expression language#Quantified postcondition parses]]
    #[test]
    fn quantified_postcondition_parses() {
        let e = parse(
            "forall(|j: usize| j < xs.len() ==> xs[j] <= xs[result])",
            &["xs".into()],
            true,
        )
        .expect("parses");
        assert_eq!(
            super::elpi(&e),
            "(e.forall \"j\" \"usize\" (e.bin \"==>\" (e.bin \"<\" (e.var \"j\") (e.len (e.var \"xs\"))) \
             (e.bin \"<=\" (e.index (e.var \"xs\") (e.var \"j\")) (e.index (e.var \"xs\") e.result))))"
        );
    }

    // @tg: verifies:: [[openspec:rs-contracts#Spec expression language#Unknown identifier is an error]]
    #[test]
    fn unknown_identifier_is_an_error() {
        let err = parse("n > 0", &ps(), false).expect_err("n is not a parameter");
        assert_eq!(
            err.message,
            "unknown name n in lh::requires; the parameters are xs, i"
        );
        assert_eq!(err.column, 1);
    }

    #[test]
    fn old_and_result_only_in_ensures() {
        assert!(parse("result == 1", &ps(), false).is_err());
        assert!(parse("old(i) == 1", &ps(), false).is_err());
        assert!(parse("i == old(i)", &ps(), true).is_ok());
    }
}
