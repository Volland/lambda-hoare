//! The opaque calls of a translated function: the `std` functions (and any other function without a
//! translated body) whose calls the trace answers. Each gets its Rust path, for the path mapping to
//! assumed contracts (`rust/elpi/lh_rs_std.elpi`) and for error messages.

use crate::charon;
use serde_json::Value;

/// A call of an opaque function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OpaqueCall {
    /// The callee's Charon declaration id: its number in the function table.
    pub id: u64,
    /// The callee's Rust path, with type parameters named: `alloc::vec::Vec::<T>::push`.
    pub path: String,
    /// The types this instance has for those parameters: `["u32"]`.
    pub types: Vec<String>,
    /// The Rust path of the function that makes the call, and where.
    pub caller: String,
    pub span: String,
}

/// Charon wraps types, names and spans in a tag of the sharing mode: `{"Untagged": x}`.
fn untag(j: &Value) -> &Value {
    j.get("Untagged").unwrap_or(j)
}

/// The declaration `id` of a list of `Ok`/`Err` entries.
fn decl<'a>(crate_: &'a Value, list: &str, id: u64) -> Option<&'a Value> {
    crate_
        .get(list)?
        .as_array()?
        .iter()
        .filter_map(|d| d.get("Ok"))
        .find(|d| d.get("def_id").and_then(Value::as_u64) == Some(id))
}

/// The path elements of a declaration's name, outermost first.
fn elems(d: &Value) -> Vec<&Value> {
    let mut out = Vec::new();
    let mut n = d.pointer("/item_meta/name").map(untag);
    while let Some(x) = n.filter(|x| !x.is_null()) {
        if let Some(e) = x.get("elem") {
            out.push(e);
        }
        n = x.get("parent").map(untag);
    }
    out.reverse();
    out
}

fn ident(e: &Value) -> Option<&str> {
    e.pointer("/Ident/0")?.as_str()
}

/// The type arguments of an `Instantiated` path element, without `Vec`'s allocator.
fn instance(crate_: &Value, e: &Value) -> Vec<String> {
    let types = e.pointer("/Instantiated/skip_binder/types");
    types
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .map(|t| type_name(crate_, t))
        .filter(|t| t != "Global")
        .collect()
}

/// A type as Rust writes it, by its last path segment; `_` for a type this module does not print.
fn type_name(crate_: &Value, t: &Value) -> String {
    let t = untag(t);
    if let Some(s) = t.get("Scalar") {
        let int = s.get("Integer").and_then(|i| {
            let i = i.get("Signed").or_else(|| i.get("Unsigned"))?;
            i.as_str()
        });
        return int.or(s.as_str()).unwrap_or("_").to_lowercase();
    }
    if let Some(id) = t.pointer("/Adt/id").and_then(Value::as_u64) {
        let Some(d) = decl(crate_, "type_decls", id) else {
            return "_".into();
        };
        let es = elems(d);
        let Some(name) = es.iter().rev().find_map(|e| ident(e)) else {
            return "_".into();
        };
        let args: Vec<String> = es.iter().flat_map(|e| instance(crate_, e)).collect();
        return if args.is_empty() {
            name.into()
        } else {
            format!("{name}<{}>", args.join(", "))
        };
    }
    if let Some(e) = t.pointer("/Slice/0") {
        return format!("[{}]", type_name(crate_, e));
    }
    if let Some(e) = t.pointer("/Ref/1") {
        return format!("&{}", type_name(crate_, e));
    }
    "_".into()
}

/// The names of `n` type parameters: `T`, or `T, E` for two (the library's only such type is
/// `Result`), or `_` for more.
fn params(n: usize) -> String {
    match n {
        1 => "T".into(),
        2 => "T, E".into(),
        n => vec!["_"; n].join(", "),
    }
}

/// The Rust path of a function declaration, and the types of the parameters the path names.
pub fn path(crate_: &Value, d: &Value) -> (String, Vec<String>) {
    let mut segs: Vec<String> = Vec::new();
    let mut types: Vec<String> = Vec::new();
    let mut in_impl = false;
    for e in elems(d) {
        if let Some(s) = ident(e) {
            segs.push(s.into());
        } else if let Some(t) = e.pointer("/Impl/Ty").map(untag) {
            in_impl = true;
            let t = t.get("skip_binder").unwrap_or(t);
            let adt = untag(t).pointer("/Adt/id").and_then(Value::as_u64);
            match adt.and_then(|id| decl(crate_, "type_decls", id)) {
                Some(a) => {
                    // the type's own path: `core::option::Option::<T>`
                    let es = elems(a);
                    segs = es
                        .iter()
                        .filter_map(|e| ident(e))
                        .map(String::from)
                        .collect();
                    types = es.iter().flat_map(|e| instance(crate_, e)).collect();
                    if !types.is_empty() {
                        segs.push(format!("<{}>", params(types.len())));
                    }
                }
                None => {
                    segs.push("<impl T>".into());
                    types = vec![type_name(crate_, t)];
                }
            }
        } else if let Some(t) = e.pointer("/Impl/Trait/impl_trait").map(untag) {
            // a trait method is named by its types: `<u32 as core::convert::From<u8>>::from`
            in_impl = true;
            let t = t.get("skip_binder").unwrap_or(t);
            let args: Vec<String> = t
                .pointer("/generics/types")
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
                .map(|t| type_name(crate_, t))
                .collect();
            let name = t
                .get("id")
                .and_then(Value::as_u64)
                .and_then(|id| decl(crate_, "trait_decls", id))
                .map(|d| {
                    let es = elems(d);
                    let ids: Vec<&str> = es.iter().filter_map(|e| ident(e)).collect();
                    ids.join("::")
                })
                .unwrap_or_else(|| "_".into());
            let me = args.first().map_or("_", String::as_str);
            let rest = args.get(1..).unwrap_or(&[]).join(", ");
            let rest = if rest.is_empty() {
                rest
            } else {
                format!("<{rest}>")
            };
            segs = vec![format!("<{me} as {name}{rest}>")];
        } else if !in_impl {
            // a free function's own type arguments: `core::cmp::min::<T>`
            types = instance(crate_, e);
            if !types.is_empty() {
                segs.push(format!("<{}>", params(types.len())));
            }
        }
    }
    (segs.join("::"), types)
}

/// The unary numerals that follow `ctor` in a function table in the signature's syntax.
fn table_ids(table: &str, ctor: &str) -> Vec<u64> {
    table
        .split(ctor)
        .skip(1)
        .map(|rest| {
            let end = rest.find('z').unwrap_or(0);
            rest[..end].matches('s').count() as u64
        })
        .collect()
}

/// Collects the calls of functions in `opaque` below `j`; `span` is the innermost statement's.
fn calls<'a>(j: &'a Value, span: Option<&'a Value>, out: &mut Vec<(u64, Option<&'a Value>)>) {
    match j {
        Value::Object(o) => {
            let span = o.get("span").or(span);
            if let Some(id) = j.pointer("/Call/call/func/Regular/kind/Fun") {
                out.extend(id.as_u64().map(|id| (id, span)));
            }
            o.values().for_each(|v| calls(v, span, out));
        }
        Value::Array(a) => a.iter().for_each(|v| calls(v, span, out)),
        _ => {}
    }
}

/// `file:line:col` of a Charon span.
fn show_span(files: &[(u64, String)], s: Option<&Value>) -> String {
    let data = s.map(untag).and_then(|s| s.get("data"));
    let num = |p: &str| data.and_then(|d| d.pointer(p)).and_then(Value::as_u64);
    match (num("/file_id"), num("/beg/line"), num("/beg/col")) {
        (Some(f), Some(l), Some(c)) => charon::span(files, &format!("{f}:{l}:{c}")),
        _ => "?".into(),
    }
}

/// The opaque calls in the bodies of `table`, each callee once per caller, in table order.
// @tg: implements:: [[openspec:rs-std-contracts#Path mapping]] {confidence: partial}
pub fn opaque_calls(llbc: &Value, table: &str) -> Vec<OpaqueCall> {
    let Some(crate_) = llbc.get("translated") else {
        return Vec::new();
    };
    let files = charon::files(llbc);
    let opaque = table_ids(table, "ft_opaque ");
    let mut out: Vec<OpaqueCall> = Vec::new();
    for b in table_ids(table, "ft_body ") {
        let Some(d) = decl(crate_, "fun_decls", b) else {
            continue;
        };
        let caller = path(crate_, d).0;
        let mut found = Vec::new();
        calls(d.get("body").unwrap_or(&Value::Null), None, &mut found);
        for (id, span) in found {
            if !opaque.contains(&id) || out.iter().any(|c| c.id == id && c.caller == caller) {
                continue;
            }
            if let Some(d) = decl(crate_, "fun_decls", id) {
                let (path, types) = path(crate_, d);
                out.push(OpaqueCall {
                    id,
                    path,
                    types,
                    caller: caller.clone(),
                    span: show_span(&files, span),
                });
            }
        }
    }
    out
}
