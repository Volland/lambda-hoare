import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.Factorial

/-! The certificate of `factorial` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/factorial.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.factorial

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.Factorial

/-- The loop invariant: `f = (i - 1)!`, `1 ≤ i ≤ n + 1`. -/
def factorial_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 1 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" + 1 ∧
  σ.loc "f" = Int.ofNat (fact ((σ.loc "i").toNat - 1))

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [factorial_inv] })]

end LambdaHoare.Certs.Textbook.factorial
