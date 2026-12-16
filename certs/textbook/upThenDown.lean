import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.UpThenDown

/-! The certificate of `upThenDown` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/upThenDown.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.upThenDown

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.UpThenDown

/-- First loop: `0 ≤ x ≤ n`. -/
def upThenDown_inv1 : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "x" ∧ σ.loc "x" ≤ σ₀.glob.vars "n"

/-- Second loop: `mid = n`, `0 ≤ x`. -/
def upThenDown_inv2 : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ σ.loc "mid" = σ₀.glob.vars "n" ∧ 0 ≤ σ.loc "x"

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [upThenDown_inv1, upThenDown_inv2] })]

end LambdaHoare.Certs.Textbook.upThenDown
