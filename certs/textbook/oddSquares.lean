import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.OddSquares

/-! The certificate of `oddSquares` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/oddSquares.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.oddSquares

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.OddSquares

/-- The loop invariant: `s = i²`, `0 ≤ i ≤ n`. -/
def oddSquares_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧
  σ.loc "s" = σ.loc "i" * σ.loc "i"

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [oddSquares_inv] })]

end LambdaHoare.Certs.Textbook.oddSquares
