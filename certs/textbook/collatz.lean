import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.Collatz

/-! The certificate of `collatz` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/collatz.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.collatz

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.Collatz

/-- The loop invariant: `1 ≤ v`, `0 ≤ steps ≤ budget`. -/
def collatz_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 1 ≤ σ.loc "v" ∧ 0 ≤ σ.loc "steps" ∧ σ.loc "steps" ≤ σ₀.glob.vars "budget"

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [collatz_inv] })]

end LambdaHoare.Certs.Textbook.collatz
