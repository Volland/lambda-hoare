import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.Majority

/-! The certificate of `majority` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/majority.lean`:
its definitions, copied verbatim, and its loop invariants. Its 2 cuts are dropped: λHoare certificates hold no cut. -/

namespace LambdaHoare.Certs.Textbook.majority

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.Majority

/-- The loop invariant: the pairing bounds of Boyer–Moore over `a[0..i)`. -/
def majority_inv : Inv := fun σ₀ σ =>
  let a := σ₀.glob.arrs "a"
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧ 0 ≤ σ.loc "cnt" ∧
  (∀ x : Int, x ≠ σ.loc "cand" →
    2 * ((a.take (σ.loc "i").toNat).count x : Int) ≤ σ.loc "i" - σ.loc "cnt") ∧
  2 * ((a.take (σ.loc "i").toNat).count (σ.loc "cand") : Int) ≤ σ.loc "i" + σ.loc "cnt"

/-- The cut after either conditional: the same bounds, over `a[0..i]`. -/
def majority_cut : Inv := fun σ₀ σ =>
  let a := σ₀.glob.arrs "a"
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" < σ₀.glob.vars "n" ∧ 0 ≤ σ.loc "cnt" ∧
  (∀ x : Int, x ≠ σ.loc "cand" →
    2 * ((a.take ((σ.loc "i").toNat + 1)).count x : Int) ≤ σ.loc "i" + 1 - σ.loc "cnt") ∧
  2 * ((a.take ((σ.loc "i").toNat + 1)).count (σ.loc "cand") : Int) ≤ σ.loc "i" + 1 + σ.loc "cnt"

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [majority_inv] })]

end LambdaHoare.Certs.Textbook.majority
