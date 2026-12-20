import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.TwoSpeeds

/-! The certificate of `twoSpeeds` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/twoSpeeds.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.twoSpeeds

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.TwoSpeeds

/-- The loop invariant: `y = 3x`, `0 ≤ x ≤ n`. -/
def twoSpeeds_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "x" ∧ σ.loc "x" ≤ σ₀.glob.vars "n" ∧ σ.loc "y" = 3 * σ.loc "x"

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [twoSpeeds_inv] })]

end LambdaHoare.Certs.Textbook.twoSpeeds
