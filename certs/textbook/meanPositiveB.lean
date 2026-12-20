import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.MeanPositiveB

/-! The certificate of `meanPositiveB` (Textbook), written by hand from Meta's WP reference
`refs/textbook/wp/meanPositiveB.lean`: its loop invariants, restated over `σ₀` where the reference
generalizes the entry state. -/

namespace LambdaHoare.Certs.Textbook.meanPositiveB

open LHL LHL.Vcgen LHL.Bench.Textbook LHL.Bench.Textbook.MeanPositiveB

/-- The loop invariant, from the reference's `WpD.whileInv` (refs/textbook/wp/meanPositiveB.lean),
    with the reference's `xs` written as `σ₀.glob.arrs "a"`. -/
def meanPositiveB_inv : Inv := fun σ₀ τ =>
  τ.glob = σ₀.glob ∧ 0 ≤ τ.loc "i" ∧ τ.loc "i" ≤ σ₀.glob.vars "n" ∧
    τ.loc "cnt" = ((((σ₀.glob.arrs "a").take (τ.loc "i").toNat).filter (0 < ·)).length : Int) ∧
    τ.loc "tot" = (((σ₀.glob.arrs "a").take (τ.loc "i").toNat).filter (0 < ·)).sum

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [meanPositiveB_inv] })]

end LambdaHoare.Certs.Textbook.meanPositiveB
