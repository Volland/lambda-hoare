import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.CountUpDown

/-! The certificate of `countUpDown` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/countUpDown.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.countUpDown

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.CountUpDown

/-- The loop invariant: `x + y = n`, `0 ≤ x`. -/
def countUpDown_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ σ.loc "x" + σ.loc "y" = σ₀.glob.vars "n" ∧ 0 ≤ σ.loc "x"

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [countUpDown_inv] })]

end LambdaHoare.Certs.Textbook.countUpDown
