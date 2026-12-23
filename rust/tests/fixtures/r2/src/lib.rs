// @tg: verifies:: [[openspec:rs-translator#Unsupported constructs fail closed]]
//! Fixtures for R2's refusals: `cargo lh translate` must refuse `with_asm` (inline assembly),
//! `ident` (still generic), the specs of `made_by_macro`, `bad_name` and `bad_lean`, and translate
//! `mid` (the `BinOp::Sub` mutation test).
#![cfg_attr(lh_verify, feature(register_tool))]
#![cfg_attr(lh_verify, register_tool(lh))]
#![allow(unsafe_code)]

use lh_spec::{requires, requires_lean};

/// Inline assembly: `StatementKind::InlineAsm`.
pub fn with_asm(x: u32) -> u32 {
    // SAFETY: an empty instruction sequence touches nothing.
    unsafe { core::arch::asm!("", options(nomem, nostack, preserves_flags)) };
    x
}

/// A generic function extracted as a root: no instance to monomorphise.
pub fn ident<T>(x: T) -> T {
    x
}

macro_rules! make {
    ($name:ident) => {
        /// A function a `macro_rules!` expansion defines, with a spec.
        #[requires(true)]
        pub fn $name(x: u32) -> u32 {
            x
        }
    };
}
make!(made_by_macro);

/// A spec naming no parameter: `unknown name n in lh::requires`.
#[requires(n > 0)]
pub fn bad_name(xs: &[u32], i: usize) -> u32 {
    xs[i]
}

/// Raw Lean that does not elaborate: `o` is a value, not a number.
#[requires_lean("o < 3")]
pub fn bad_lean(o: Option<u32>) -> u32 {
    o.unwrap_or(0)
}

/// The midpoint without overflow: `lo + (hi - lo) / 2` (`BinOp::Sub`).
pub fn mid(lo: usize, hi: usize) -> usize {
    lo + (hi - lo) / 2
}

const LIMIT: u32 = 65521;
const TWICE: u32 = LIMIT * 2;
static START: u32 = 7;

/// Reads an integer constant: translated, with the literal in place of `LIMIT` (R4).
pub fn with_const(x: u32) -> u32 {
    x % LIMIT
}

/// Reads a constant whose initializer computes: `PlaceKind::Global`, refused.
pub fn with_computed_const(x: u32) -> u32 {
    x % TWICE
}

/// Reads a `static`: `PlaceKind::Global`, refused.
pub fn with_static(x: u32) -> u32 {
    x % START
}
