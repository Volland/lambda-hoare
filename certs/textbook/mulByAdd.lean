import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.MulByAdd

/-! The certificate of `mulByAdd` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/mulByAdd.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.mulByAdd

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.MulByAdd

/-- The loop invariant: `acc = i·b`, `0 ≤ i ≤ a`. -/
def mulByAdd_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "a" ∧
  σ.loc "acc" = σ.loc "i" * σ₀.glob.vars "b"

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [mulByAdd_inv] })]

end LambdaHoare.Certs.Textbook.mulByAdd
