import LambdaHoareRust.Statement
import Lean

/-!
What the signature's bit arithmetic computes, in terms of `Bits.toNat` (`Statement.lean`):
the facts a proof over symbolic integers uses instead of inverting the adder bit by bit.
Untrusted, proved over the export.
-/

namespace LambdaHoare.Rust.Llbc

/-- A bit as a number. -/
def Bit.val : Bit → Nat
  | .k0 => 0
  | .k1 => 1

/-- The width of a bit string. -/
def Bits.len : Bits → Nat
  | .bnil => 0
  | .bc _ bs => bs.len + 1

@[simp] theorem Bit.val_k0 : Bit.val .k0 = 0 := rfl
@[simp] theorem Bit.val_k1 : Bit.val .k1 = 1 := rfl
@[simp] theorem Bits.len_bnil : Bits.len .bnil = 0 := rfl
@[simp] theorem Bits.len_bc (x : Bit) (bs : Bits) : Bits.len (.bc x bs) = bs.len + 1 := rfl
@[simp] theorem Bits.toNat_bnil : Bits.toNat .bnil = 0 := rfl
@[simp] theorem Bits.toNat_bc (x : Bit) (bs : Bits) : Bits.toNat (.bc x bs) = 2 * bs.toNat + x.val := by
  cases x <;> rfl

theorem Bit.val_le (x : Bit) : x.val ≤ 1 := by cases x <;> decide

theorem Bits.toNat_lt (bs : Bits) : bs.toNat < 2 ^ bs.len := by
  induction bs with
  | bnil => decide
  | bc x bs ih => simp only [toNat_bc, len_bc, Nat.pow_succ]; have := x.val_le; omega

/-- A full adder adds. -/
theorem Fa.spec {c x y s co : Bit} (h : Fa c x y s co) : s.val + 2 * co.val = c.val + x.val + y.val := by
  cases h <;> rfl

/-- The ripple-carry adder adds, carry included, on strings of one width. -/
theorem Addc.spec {c : Bit} {a b r : Bits} {co : Bit} (h : Addc c a b r co) :
    b.len = a.len ∧ r.len = a.len ∧ r.toNat + 2 ^ a.len * co.val = a.toNat + b.toNat + c.val := by
  induction h with
  | addc_nil => simp
  | @addc_cons c x a y b s r co c1 _ hf ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have hs := hf.spec
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    simp only [Bits.toNat_bc, Bits.len_bc, Nat.pow_succ]
    generalize 2 ^ a.len = P at h3 ⊢
    cases co <;> simp at h3 ⊢ <;> omega

/-- Unsigned addition and its overflow flag: `z` is the sum modulo `2 ^ w`, `f` says whether it
wrapped. -/
theorem iadd_u {X Y Z : Bits} {A : Ares} {F : Bit} (hi : Iadd .sg_u X Y A) (ha : Aflag A Z F) :
    X.len = Y.len ∧ Z.len = Y.len ∧ Z.toNat + 2 ^ Y.len * F.val = X.toNat + Y.toNat := by
  cases hi with
  | binop_add_unsigned hc =>
    cases ha; obtain ⟨h1, h2, h3⟩ := hc.spec; refine ⟨h1.symm, h2.trans h1.symm, ?_⟩; rw [h1]; simpa using h3
  | binop_add_unsigned_overflow hc =>
    cases ha; obtain ⟨h1, h2, h3⟩ := hc.spec; refine ⟨h1.symm, h2.trans h1.symm, ?_⟩; rw [h1]; simpa using h3

/-- Unsigned addition that did not wrap: the exact sum. -/
theorem iadd_u_ok {X Y Z : Bits} (hi : Iadd .sg_u X Y (.ar_ok Z)) :
    X.len = Y.len ∧ Z.len = Y.len ∧ Z.toNat = X.toNat + Y.toNat := by
  simpa using iadd_u hi .aflag_ok

/-- Unsigned addition that wrapped: the sum reached `2 ^ w`. -/
theorem iadd_u_ovf {X Y Z : Bits} (hi : Iadd .sg_u X Y (.ar_ovf Z)) :
    X.len = Y.len ∧ Z.len = Y.len ∧ Z.toNat + 2 ^ Y.len = X.toNat + Y.toNat := by
  simpa using iadd_u hi .aflag_ovf

/-- Unsigned addition with overflow flag (`bi_addo` on an unsigned type): `z` is the sum modulo
`2 ^ w` and `f` says whether it wrapped. -/
theorem addo_u {X Y Z : Bits} {A : Ares} {F : Bit} (ho : Oflag .bi_addo .sg_u X Y A)
    (ha : Aflag A Z F) :
    X.len = Y.len ∧ Z.len = Y.len ∧ Z.toNat + 2 ^ Y.len * F.val = X.toNat + Y.toNat := by
  cases ho with
  | oflag_add hi => exact iadd_u hi ha

end LambdaHoare.Rust.Llbc

namespace LambdaHoare.Rust.Proof
open Lean Meta Elab Tactic LambdaHoare.Rust.Llbc

/-- Arithmetic facts, as `Nat` equations, for the bit-arithmetic hypotheses in the context
(`iadd_u_ok`, `iadd_u_ovf`). -/
def arithFacts (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  for h in (← getLCtx) do
    if h.isImplementationDetail then continue
    let ty ← instantiateMVars h.type
    if ty.isAppOfArity ``Iadd 4 && (ty.getArg! 0).isConstOf ``Sgn.sg_u then
      let a := ty.getArg! 3
      let lem := if a.isAppOf ``Ares.ar_ok then ``iadd_u_ok
        else if a.isAppOf ``Ares.ar_ovf then ``iadd_u_ovf else Name.anonymous
      unless lem.isAnonymous do
        let (_, g') ← g.note `harith (← mkAppM lem #[h.toExpr])
        g := g'
  return g

/-- Add the arithmetic facts of the context's bit arithmetic (`arithFacts`). -/
elab "rs_arith_facts" : tactic => liftMetaTactic fun g => return [← arithFacts g]

/-- Close the goal by arithmetic: the facts of the bit arithmetic in the context, the values of
literal bit strings, then `omega`. -/
macro "rs_arith" : tactic => `(tactic| (
  rs_arith_facts
  simp only [Bits.toNat_bc, Bits.toNat_bnil, Bits.len_bc, Bits.len_bnil, Bit.val_k0, Bit.val_k1,
    decide_eq_true_eq, Int.ofNat_eq_natCast, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow,
    Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at * <;>
  omega))

end LambdaHoare.Rust.Proof
