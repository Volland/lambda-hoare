import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.GaussSumA

/-! The certificate of `gaussSumA` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/gaussSumA.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.gaussSumA

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.GaussSumA

/-- The loop invariant: `2s = i(i - 1)`, `1 ≤ i ≤ n + 1`. -/
def gaussSumA_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 1 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" + 1 ∧
  2 * σ.loc "s" = σ.loc "i" * (σ.loc "i" - 1)

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [gaussSumA_inv] })]

end LambdaHoare.Certs.Textbook.gaussSumA
