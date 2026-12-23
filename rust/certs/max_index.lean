import LambdaHoareRust.Proof.Cert

/-!
The certificate of `s5_conformance::max_index` (`rust/examples/s5/src/lib.rs`): one loop invariant,
no intermediate assertion. Untrusted: `lh_rs_wp` checks that it is an invariant, and the kernel
checks the proof.

```rust
pub fn max_index(xs: &[i32]) -> usize {
    let mut m = 0; let mut i = 1;
    while i < xs.len() { if xs[i] > xs[m] { m = i; } i += 1; }
    m
}
```

Locals at the loop's head: `2` is `m`, `3` is `i`.
-/

namespace LambdaHoare.Rust.Out.s5_conformance
open LambdaHoare.Rust LambdaHoare.Rust.Llbc LambdaHoare.Rust.Proof

-- @tg: implements:: [[openspec:rs-proof#Rust certificates]]
/-- Loop 0: `m < i ≤ len`, and `xs[m]` is a largest of the first `i` elements (signed). -/
def max_index.cert : FnAnn where
  invs := [fun args _ τ => match args with
    | [.shr (.v_array es)] => ∃ m i, LocalIs τ 2 (.v_int .usize m) ∧ LocalIs τ 3 (.v_int .usize i) ∧
        m.len = 64 ∧ i.len = 64 ∧ m.toNat < i.toNat ∧ i.toNat ≤ es.len ∧ es.IsMaxTo i.toNat m.toNat
    | _ => False]

/-- A wrong first try: nothing bounds `m`, so `xs[m]` may be out of bounds. -/
def max_index.weak : FnAnn where
  invs := [fun args _ τ => match args with
    | [.shr (.v_array es)] => ∃ m i, LocalIs τ 2 (.v_int .usize m) ∧ LocalIs τ 3 (.v_int .usize i) ∧
        m.len = 64 ∧ i.len = 64 ∧ i.toNat ≤ es.len
    | _ => False]

/-- The candidates for `max_index` (function 5), in the order `lh_rs_wp candidates :=` tries them. -/
def max_index.candidates : RsCandidates := [(5, [max_index.weak, max_index.cert])]

end LambdaHoare.Rust.Out.s5_conformance
