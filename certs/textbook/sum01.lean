import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.Sum01

/-! The certificate of `sum01` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/sum01.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.sum01

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.Sum01

/-- The loop invariant: `sn = 2i`, `0 ≤ i ≤ n`. -/
def sum01_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧ σ.loc "sn" = 2 * σ.loc "i"

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [sum01_inv] })]

end LambdaHoare.Certs.Textbook.sum01
