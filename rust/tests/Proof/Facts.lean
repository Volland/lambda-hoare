import LambdaHoareRust.Proof.Plan

/-!
The proof layer's pieces in isolation: bit arithmetic closed from forward facts without inverting
the judgment, and the certificate types. Untrusted machinery; the examples are checked by the
kernel.
-/

namespace LambdaHoare.Rust.Proof
open LambdaHoare.Rust LambdaHoare.Rust.Llbc

-- @tg: verifies:: [[openspec:rs-proof#Relational premises inverted symbolically#A symbolic addition is inverted]]
/-- `*x + 1` on a free `u32` payload, as in `incr`: `Iadd` is one of the judgments `rs_inv` keeps
whole, and the sum's value comes from `iadd_u_ok`'s forward fact, not from unfolding the adder. -/
example (x z : Bits) (hx : x.len = 32)
    (h : Iadd .sg_u x (Bits.bc Bit.k1 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 (Bits.bc Bit.k0 Bits.bnil)))))))))))))))))))))))))))))))) (.ar_ok z)) : z.toNat = x.toNat + 1 ∧ z.len = 32 := by
  rs_inv
  refine ⟨?_, ?_⟩ <;> rs_arith

#guard keptJudgments.contains ``Iadd
#guard keptJudgments.contains ``Cmpi

/-- A signed comparison's outcome orders the two's-complement values (`Cmpi.s_spec`). -/
example (x y : Bits) (h : Cmpi .sg_s x y .c3_gt) : y.toInt < x.toInt := by rs_arith

-- @tg: verifies:: [[openspec:rs-proof#Rust certificates#Certificate types]]
/-- The certificate types: an invariant sees the arguments, the entry state and the state at the
loop's head; a function's annotation holds its invariants and an optional contract. -/
example : RsInv = (List Arg → St → St → Prop) := rfl
example : RsAnnots = List (Nat × FnAnn) := rfl
example (a : FnAnn) : List RsInv := a.invs
example (a : FnAnn) : Option CallSpec := a.contract
example : FnAnn := { invs := List.nil }

end LambdaHoare.Rust.Proof
