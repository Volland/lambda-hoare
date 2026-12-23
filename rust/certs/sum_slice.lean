import LambdaHoareRust.Proof.Cert

/-!
The certificate of `s5_conformance::sum_slice` (`rust/examples/s5/src/lib.rs`): one loop invariant,
no intermediate assertion. Untrusted: `lh_rs_wp` checks that it is an invariant, and the kernel
checks the proof.

```rust
pub fn sum_slice(xs: &[u32]) -> u32 {
    let mut s = 0; let mut i = 0;
    while i < xs.len() { s += xs[i]; i += 1; }
    s
}
```

Locals at the loop's head: `2` is `s`, `3` is `i`.
-/

namespace LambdaHoare.Rust.Out.s5_conformance
open LambdaHoare.Rust LambdaHoare.Rust.Llbc LambdaHoare.Rust.Proof

-- @tg: implements:: [[openspec:rs-proof#Rust certificates]]
/-- Loop 0: `i ≤ len`, `s` is the sum of the first `i` elements, and `s ≤ 999 * i` (each element is
below 1000, so the sum cannot overflow `u32`). -/
def sum_slice.cert : FnAnn where
  invs := [fun args _ τ => match args with
    | [.shr (.v_array es)] => ∃ s i, LocalIs τ 2 (.v_int .u32 s) ∧ LocalIs τ 3 (.v_int .usize i) ∧
        s.len = 32 ∧ i.len = 64 ∧ i.toNat ≤ es.len ∧ s.toNat = es.sumTo i.toNat ∧
        s.toNat ≤ 999 * i.toNat
    | _ => False]

/-- Too weak: with only `i ≤ len`, nothing keeps `s + xs[i]` from overflowing. -/
def sum_slice.weak : FnAnn where
  invs := [fun args _ τ => match args with
    | [.shr (.v_array es)] => ∃ s i, LocalIs τ 2 (.v_int .u32 s) ∧ LocalIs τ 3 (.v_int .usize i) ∧
        s.len = 32 ∧ i.len = 64 ∧ i.toNat ≤ es.len
    | _ => False]

end LambdaHoare.Rust.Out.s5_conformance
