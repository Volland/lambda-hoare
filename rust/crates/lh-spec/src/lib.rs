// @tg: implements:: [[openspec:lh-workspace#Rust sub-package skeleton]]
//! Contract attributes for λHoare. `#[lh_spec::requires(..)]` / `#[lh_spec::ensures(..)]`
//! re-emit the contract as the tool attribute `#[cfg_attr(lh_verify, lh::requires(..))]`, which
//! a normal build drops (the cfg is off) and Charon keeps in the LLBC item metadata when it builds
//! with `--cfg lh_verify` and the crate registers the tool (spike S5, route 1). The item itself is
//! unchanged.
#![forbid(unsafe_code)]

use proc_macro::TokenStream;

fn reemit(kind: &str, contract: TokenStream, item: TokenStream) -> TokenStream {
    let text = format!("#[cfg_attr(lh_verify, lh::{kind}({contract}))] {item}");
    text.parse().unwrap_or(item_or_error(kind))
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
