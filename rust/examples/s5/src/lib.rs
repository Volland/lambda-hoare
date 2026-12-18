// @tg: implements:: [[openspec:rs-conformance#Differential conformance against rustc and Miri]]
//! R1's conformance functions: spike S5's `sum`, `area` and `bump` (here `bump_ref`), and the
//! functions R1's specs run (`div`, `w`, `sh`, `neg`, `bump`, `unbox`, `get`, `push2`). Each is
//! run natively with overflow checks, under Miri, and through `#lh_rs_run`; the results must
//! agree, panics included.
//!
//! From R2 some carry contracts (`lh_spec::requires`/`ensures`), which `cargo lh translate` turns
//! into `rust/out/s5_conformance/Spec/<f>.lean`; R1's conformance does not read them.
#![forbid(unsafe_code)]
// Contracts reach Charon as the registered tool attribute `lh::…` (decisions#Contracts reach Charon).
#![cfg_attr(lh_verify, feature(register_tool))]
#![cfg_attr(lh_verify, register_tool(lh))]

use lh_spec::{ensures, ensures_lean, requires, requires_lean};

/// Spike S5: a loop over a slice.
pub fn sum(xs: &[u32]) -> u32 {
    let mut s = 0;
    for x in xs {
        s += *x;
    }
    s
}

/// Spike S5: an enum matched by reference.
pub enum Shape {
    Square(u32),
    Rect(u32, u32),
}

/// Spike S5: a `match` on an enum.
pub fn area(s: &Shape) -> u32 {
    match s {
        Shape::Square(a) => a * a,
        Shape::Rect(w, h) => w * h,
    }
}

/// Spike S5's `bump`: an update through `&mut`.
pub fn bump_ref(x: &mut i32) {
    *x += 1;
}

/// Signed division: panics on a zero divisor and on `i32::MIN / -1`.
#[requires(b != 0 && !(a == i32::MIN && b == -1))]
#[ensures(result == a / b)]
pub fn div(a: i32, b: i32) -> i32 {
    a / b
}

/// `wrapping_add`: never panics.
pub fn w(a: u8) -> u8 {
    a.wrapping_add(200)
}

/// Shift left: panics for a shift of 32 or more.
pub fn sh(a: u32, b: u32) -> u32 {
    a << b
}

/// Negation: panics on `i32::MIN`.
pub fn neg(a: i32) -> i32 {
    -a
}

/// A mutable borrow that ends before its lender is read again.
pub fn bump() -> u32 {
    let mut a = 1u32;
    {
        let r = &mut a;
        *r += 2;
    }
    a
}

/// A `Box` owned in place.
#[allow(clippy::boxed_local, reason = "the box is what R1's semantics tests")]
pub fn unbox(b: Box<(u8, u8)>) -> u8 {
    b.0 + b.1
}

/// Indexing: panics when `i` is out of bounds.
#[requires(i < xs.len())]
#[ensures(result == xs[i])]
pub fn get(xs: &[u32], i: usize) -> u32 {
    xs[i]
}

/// A `while` loop over a slice, indexing with a bounds check.
#[requires_lean(
    "match xs with | .v_array es => es.len < 1000 ∧ ∀ j, j < es.len → ∃ b, es.nth j = some (.v_int .u32 b) ∧ b.toNat < 1000 | _ => False"
)]
#[ensures_lean(
    "match xs, result with | .v_array es, .v_int .u32 b => b.toNat = es.sumNat | _, _ => False"
)]
pub fn sum_slice(xs: &[u32]) -> u32 {
    let mut s = 0;
    let mut i = 0;
    while i < xs.len() {
        s += xs[i];
        i += 1;
    }
    s
}

/// A `match` on an `Option`.
#[allow(
    clippy::manual_unwrap_or_default,
    clippy::manual_unwrap_or,
    reason = "the match on the discriminant is what R1's semantics tests"
)]
#[ensures_lean("o = .v_adt .z .v_nil → result = .v_int .u32 (bitsN 32 0)")]
pub fn get_or_zero(o: Option<u32>) -> u32 {
    match o {
        Some(x) => x,
        None => 0,
    }
}

/// An update through `&mut`: panics at `u32::MAX`.
#[requires(*x < 100)]
#[ensures(*x == old(*x) + 1)]
pub fn incr(x: &mut u32) {
    *x += 1;
}

/// An opaque `std` call (`Vec::push`), answered by the trace in R1's semantics.
pub fn push2(v: &mut Vec<u32>) {
    v.push(2);
}

/// The index of the first largest element (0 for an empty slice, which the contract excludes).
#[requires(xs.len() > 0)]
#[ensures(result < xs.len())]
#[ensures(xs[0] <= xs[result])]
#[ensures(forall(|j: usize| j < xs.len() ==> xs[j] <= xs[result]))]
pub fn max_index(xs: &[i32]) -> usize {
    let mut m = 0;
    let mut i = 1;
    while i < xs.len() {
        if xs[i] > xs[m] {
            m = i;
        }
        i += 1;
    }
    m
}

/// The midpoint without overflow; panics when `hi < lo` (`BinOp::Sub`, R2's translator mutation test).
#[requires(lo <= hi)]
#[ensures(result == lo + (hi - lo) / 2)]
pub fn mid(lo: usize, hi: usize) -> usize {
    lo + (hi - lo) / 2
}

/// A `u128` constant above `u64::MAX` (two 64-bit words in Charon's output).
pub fn big(a: u128) -> u128 {
    a.wrapping_add(18_446_744_073_709_551_621)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::panic::catch_unwind;

    #[test]
    fn values() {
        assert_eq!(sum(&[1, 2, 3]), 6);
        assert_eq!(area(&Shape::Rect(2, 3)), 6);
        assert_eq!(area(&Shape::Square(4)), 16);
        let mut x = 41;
        bump_ref(&mut x);
        assert_eq!(x, 42);
        assert_eq!(div(7, -2), -3);
        assert_eq!(w(100), 44);
        assert_eq!(sh(1, 31), 1 << 31);
        assert_eq!(neg(5), -5);
        assert_eq!(bump(), 3);
        assert_eq!(unbox(Box::new((3, 4))), 7);
        assert_eq!(get(&[1, 2], 1), 2);
        assert_eq!(sum_slice(&[1, 2, 3]), 6);
        assert_eq!(get_or_zero(Some(7)), 7);
        assert_eq!(get_or_zero(None), 0);
        let mut y = 4;
        incr(&mut y);
        assert_eq!(y, 5);
        let mut v = vec![1];
        push2(&mut v);
        assert_eq!(v, [1, 2]);
        assert_eq!(max_index(&[1, 3, 3, 2]), 1);
        assert_eq!(max_index(&[]), 0);
        assert_eq!(big(1), 18_446_744_073_709_551_622);
        assert_eq!(mid(1, 3), 2);
    }

    #[test]
    fn panics() {
        assert!(catch_unwind(|| div(i32::MIN, std::hint::black_box(-1))).is_err());
        assert!(catch_unwind(|| div(1, std::hint::black_box(0))).is_err());
        assert!(catch_unwind(|| sh(1, std::hint::black_box(32))).is_err());
        assert!(catch_unwind(|| neg(std::hint::black_box(i32::MIN))).is_err());
        assert!(catch_unwind(|| get(&[1, 2], std::hint::black_box(2))).is_err());
        assert!(catch_unwind(|| sum(&[u32::MAX, 1])).is_err());
        assert!(catch_unwind(|| unbox(Box::new((200, 100)))).is_err());
        assert!(catch_unwind(|| sum_slice(&[u32::MAX, 1])).is_err());
        assert!(catch_unwind(|| incr(&mut std::hint::black_box(u32::MAX))).is_err());
        assert!(catch_unwind(|| mid(3, std::hint::black_box(1))).is_err());
    }
}
