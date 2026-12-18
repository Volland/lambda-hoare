// @tg: implements:: [[openspec:lh-workspace#Rust sub-package skeleton]]
// @tg: implements:: [[openspec:rs-contracts#Spec attributes are inert on stable]]
//! Contract attributes for λHoare. `#[lh_spec::requires(..)]` / `#[lh_spec::ensures(..)]`
//! re-emit the contract as the tool attribute `#[cfg_attr(lh_verify, lh::requires(..))]`, which
//! a normal build drops (the cfg is off) and Charon keeps in the LLBC item metadata when it builds
//! with `--cfg lh_verify` and the crate registers the tool (spike S5, route 1). The item itself is
//! unchanged. The `_lean` forms carry a Lean proposition as a string literal.
#![forbid(unsafe_code)]

use proc_macro::TokenStream;

fn reemit(kind: &str, contract: TokenStream, item: TokenStream) -> TokenStream {
    // Only the attribute is re-parsed from text: the item keeps its tokens, and so its spans
    // (a panic in the function still points into its body).
    let attr = format!("#[cfg_attr(lh_verify, lh::{kind}({contract}))]");
    match attr.parse::<TokenStream>() {
        Ok(mut out) => {
            out.extend(item);
            out
        }
        Err(_) => item_or_error(kind),
    }
}

fn item_or_error(kind: &str) -> TokenStream {
    format!("compile_error!(\"lh_spec::{kind}: the contract does not re-parse\");")
        .parse()
        .unwrap_or_default()
}

/// A precondition, carried to Charon as `lh::requires`.
#[proc_macro_attribute]
pub fn requires(contract: TokenStream, item: TokenStream) -> TokenStream {
    reemit("requires", contract, item)
}

/// A postcondition (`result` names the return value), carried to Charon as `lh::ensures`.
#[proc_macro_attribute]
pub fn ensures(contract: TokenStream, item: TokenStream) -> TokenStream {
    reemit("ensures", contract, item)
}

/// A precondition written as a Lean proposition (a string literal), carried to Charon as
/// `lh::requires_lean`: each parameter names its value (`LambdaHoare.Rust.Llbc.Val`).
#[proc_macro_attribute]
pub fn requires_lean(contract: TokenStream, item: TokenStream) -> TokenStream {
    reemit("requires_lean", contract, item)
}

/// A postcondition written as a Lean proposition, carried to Charon as `lh::ensures_lean`.
#[proc_macro_attribute]
pub fn ensures_lean(contract: TokenStream, item: TokenStream) -> TokenStream {
    reemit("ensures_lean", contract, item)
}
