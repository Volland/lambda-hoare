import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.ReverseArr

/-! The certificate of `reverseArr` (Textbook), written by hand from Meta's WP reference
`refs/textbook/wp/reverseArr.lean`: its loop invariants, restated over `σ₀` where the reference
generalizes the entry state. -/

namespace LambdaHoare.Certs.Textbook.reverseArr

open LHL LHL.Vcgen LHL.Bench.Textbook LHL.Bench.Textbook.ReverseArr

/-- The loop invariant, from the reference's `WpD.whileInv` (refs/textbook/wp/reverseArr.lean),
    with the reference's `xs` written as `σ₀.glob.arrs "a"`. -/
def reverseArr_inv : Inv := fun σ₀ τ =>
  τ.glob.vars = σ₀.glob.vars ∧ τ.glob.arrs "a" = σ₀.glob.arrs "a" ∧
    (τ.glob.arrs "b").length = (σ₀.glob.arrs "a").length ∧ 0 ≤ τ.loc "i" ∧ τ.loc "i" ≤ σ₀.glob.vars "n" ∧
    ∀ j < (τ.loc "i").toNat, (τ.glob.arrs "b").getD j 0 =
      (σ₀.glob.arrs "a").getD ((σ₀.glob.arrs "a").length - 1 - j) 0

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [reverseArr_inv] })]

end LambdaHoare.Certs.Textbook.reverseArr
