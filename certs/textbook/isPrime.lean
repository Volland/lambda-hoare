import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.IsPrime

/-! The certificate of `isPrime` (Textbook), written by hand from Meta's WP reference
`refs/textbook/wp/isPrime.lean`: its loop invariants, restated over `σ₀` where the reference
generalizes the entry state. -/

namespace LambdaHoare.Certs.Textbook.isPrime

open LHL LHL.Vcgen LHL.Bench.Textbook LHL.Bench.Textbook.IsPrime

/-- The loop invariant, from the reference's `WpD.whileInv` (refs/textbook/wp/isPrime.lean). -/
def isPrime_inv : Inv := fun σ₀ τ =>
  τ.glob = σ₀.glob ∧ 2 ≤ τ.loc "d" ∧ (τ.loc "p" = 1 ∨ τ.loc "p" = 0) ∧
    (τ.loc "p" = 1 → ∀ k, 1 < k → k < τ.loc "d" → ¬ k ∣ σ₀.glob.vars "n") ∧
    (τ.loc "p" = 0 → 2 ≤ τ.loc "w" ∧ τ.loc "w" < σ₀.glob.vars "n" ∧ τ.loc "w" ∣ σ₀.glob.vars "n")

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [isPrime_inv] })]

end LambdaHoare.Certs.Textbook.isPrime
