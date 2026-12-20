import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.DivModB

/-! The certificate of `divModB` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/divModB.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.divModB

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.DivModB

/-- The loop invariant: `q·y + r = x`, `0 ≤ r`. -/
def divModB_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ σ.loc "q" * σ₀.glob.vars "y" + σ.loc "r" = σ₀.glob.vars "x" ∧ 0 ≤ σ.loc "r"

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [divModB_inv] })]

end LambdaHoare.Certs.Textbook.divModB
