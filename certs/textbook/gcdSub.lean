import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.GcdSub

/-! The certificate of `gcdSub` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/gcdSub.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.gcdSub

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.GcdSub

/-- The loop invariant: `a, b ≥ 1` have the same common divisors as `x, y`. -/
def gcdSub_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 1 ≤ σ.loc "a" ∧ 1 ≤ σ.loc "b" ∧
  ∀ d : Int, (d ∣ σ.loc "a" ∧ d ∣ σ.loc "b") ↔ (d ∣ σ₀.glob.vars "x" ∧ d ∣ σ₀.glob.vars "y")

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [gcdSub_inv] })]

end LambdaHoare.Certs.Textbook.gcdSub
