import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.ParityLoopA

/-! The certificate of `parityLoopA` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/parityLoopA.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.parityLoopA

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.ParityLoopA

/-- The loop invariant: `e = ⌈i/2⌉`, `o = ⌊i/2⌋`, `0 ≤ i ≤ n`. -/
def parityLoopA_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧
  σ.loc "e" = (σ.loc "i" + 1) / 2 ∧ σ.loc "o" = σ.loc "i" / 2

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [parityLoopA_inv] })]

end LambdaHoare.Certs.Textbook.parityLoopA
