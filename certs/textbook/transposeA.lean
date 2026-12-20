import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.TransposeA

/-! The certificate of `transposeA` (Textbook), written by hand from Meta's WP reference
`refs/textbook/wp/transposeA.lean`: its loop invariants, restated over `σ₀` where the reference
generalizes the entry state. -/

namespace LambdaHoare.Certs.Textbook.transposeA

open LHL LHL.Vcgen LHL.Bench.Textbook LHL.Bench.Textbook.TransposeA

/-- The outer loop's invariant, from the reference (refs/textbook/wp/transposeA.lean), with its
    `R`, `C` and `A` written as `(σ₀.glob.vars "r").toNat`, `(σ₀.glob.vars "c").toNat` and `σ₀.glob.arrs "a"`. -/
def transposeA_inv : Inv := fun σ₀ τ =>
  τ.glob.vars = σ₀.glob.vars ∧ τ.glob.arrs "a" = σ₀.glob.arrs "a" ∧
    (τ.glob.arrs "b").length = (σ₀.glob.vars "r").toNat * (σ₀.glob.vars "c").toNat ∧
    ∃ i : Nat, τ.loc "i" = i ∧ i ≤ (σ₀.glob.vars "r").toNat ∧
      ∀ i' < i, ∀ j' < (σ₀.glob.vars "c").toNat,
        (τ.glob.arrs "b").getD (j' * (σ₀.glob.vars "r").toNat + i') 0 =
          (σ₀.glob.arrs "a").getD (i' * (σ₀.glob.vars "c").toNat + j') 0

/-- The inner loop's invariant, from the same reference. -/
def transposeA_inv2 : Inv := fun σ₀ υ =>
  υ.glob.vars = σ₀.glob.vars ∧ υ.glob.arrs "a" = σ₀.glob.arrs "a" ∧
    (υ.glob.arrs "b").length = (σ₀.glob.vars "r").toNat * (σ₀.glob.vars "c").toNat ∧
    ∃ i : Nat, υ.loc "i" = i ∧ i < (σ₀.glob.vars "r").toNat ∧
      ∃ j : Nat, υ.loc "j" = j ∧ j ≤ (σ₀.glob.vars "c").toNat ∧
        (∀ i' < i, ∀ j' < (σ₀.glob.vars "c").toNat,
          (υ.glob.arrs "b").getD (j' * (σ₀.glob.vars "r").toNat + i') 0 =
            (σ₀.glob.arrs "a").getD (i' * (σ₀.glob.vars "c").toNat + j') 0) ∧
        ∀ j' < j, (υ.glob.arrs "b").getD (j' * (σ₀.glob.vars "r").toNat + i) 0 =
          (σ₀.glob.arrs "a").getD (i * (σ₀.glob.vars "c").toNat + j') 0

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [transposeA_inv, transposeA_inv2] })]

end LambdaHoare.Certs.Textbook.transposeA
