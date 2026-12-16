import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.IsqrtA

/-! The certificate of `isqrtA` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/isqrtA.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.isqrtA

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.IsqrtA

/-- The loop invariant: `0 ≤ r`, `r² ≤ n`. -/
def isqrtA_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "r" ∧ σ.loc "r" * σ.loc "r" ≤ σ₀.glob.vars "n"

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [isqrtA_inv] })]

end LambdaHoare.Certs.Textbook.isqrtA
