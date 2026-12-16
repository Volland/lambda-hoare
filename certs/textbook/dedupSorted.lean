import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.DedupSorted

/-! The certificate of `dedupSorted` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/dedupSorted.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.dedupSorted

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.DedupSorted

/-- The loop invariant: integers and `a` unchanged, `|b| = n`, `1 ≤ m ≤ i ≤ n`,
    `b[0..m)` collapses `a[0..i)`, and `b[m - 1] = a[i - 1]`. -/
def dedupSorted_inv : Inv := fun σ₀ σ =>
  let a := σ₀.glob.arrs "a"
  σ.glob.vars = σ₀.glob.vars ∧ σ.glob.arrs "a" = a ∧
  (σ.glob.arrs "b").length = a.length ∧
  1 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧ 1 ≤ σ.loc "m" ∧ σ.loc "m" ≤ σ.loc "i" ∧
  (σ.glob.arrs "b").take (σ.loc "m").toNat = dedupAdj (a.take (σ.loc "i").toNat) ∧
  (σ.glob.arrs "b")[(σ.loc "m" - 1).toNat]?.getD 0 = a[(σ.loc "i").toNat - 1]?.getD 0

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [dedupSorted_inv] })]

end LambdaHoare.Certs.Textbook.dedupSorted
