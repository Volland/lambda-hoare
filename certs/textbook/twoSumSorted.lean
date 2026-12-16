import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.TwoSumSorted

/-! The certificate of `twoSumSorted` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/twoSumSorted.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.twoSumSorted

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.TwoSumSorted

/-- No pair with a member outside `[lo, hi]` sums to the target. -/
def twoSumSorted_excl (a : List Int) (t lo hi : Int) : Prop :=
  ∀ i j : Nat, i < j → j < a.length → ((i : Int) < lo ∨ hi < (j : Int)) →
    a[i]?.getD 0 + a[j]?.getD 0 ≠ t

/-- The loop invariant: globals unchanged, `0 ≤ lo ≤ hi + 1`, `hi < n`; either nothing
    found and every pair leaving `[lo, hi]` excluded, or `(lo, hi)` is a solution. -/
def twoSumSorted_inv : Inv := fun σ₀ σ =>
  let a := σ₀.glob.arrs "a"
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "lo" ∧ σ.loc "hi" < σ₀.glob.vars "n" ∧
  σ.loc "lo" ≤ σ.loc "hi" + 1 ∧
  ((σ.loc "found" = 0 ∧ twoSumSorted_excl a (σ₀.glob.vars "target") (σ.loc "lo") (σ.loc "hi")) ∨
   (σ.loc "found" = 1 ∧ σ.loc "lo" < σ.loc "hi" ∧ (σ.loc "hi").toNat < a.length ∧
     a[(σ.loc "lo").toNat]?.getD 0 + a[(σ.loc "hi").toNat]?.getD 0 = σ₀.glob.vars "target"))

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [twoSumSorted_inv] })]

end LambdaHoare.Certs.Textbook.twoSumSorted
