import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.ExtGcd

/-! The certificate of `extGcd` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/extGcd.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.extGcd

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.ExtGcd

/-- The loop invariant: globals unchanged, `1 ≤ a`, `0 ≤ b`, Bézout's identities for
    `a` and `b`, and `(a, b)` has the common divisors of `(x, y)`. -/
def extGcd_inv : Inv := fun σ₀ σ =>
  let x := σ₀.glob.vars "x"
  let y := σ₀.glob.vars "y"
  σ.glob = σ₀.glob ∧ 1 ≤ σ.loc "a" ∧ 0 ≤ σ.loc "b" ∧
  σ.loc "sa" * x + σ.loc "ta" * y = σ.loc "a" ∧
  σ.loc "sb" * x + σ.loc "tb" * y = σ.loc "b" ∧
  ∀ d : Int, (d ∣ σ.loc "a" ∧ d ∣ σ.loc "b") ↔ (d ∣ x ∧ d ∣ y)

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [extGcd_inv] })]

end LambdaHoare.Certs.Textbook.extGcd
