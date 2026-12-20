import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.DigitSum

/-! The certificate of `digitSum` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/digitSum.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.digitSum

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.DigitSum

/-- The loop invariant: `s + digits(v) = digits(n)`, `0 ≤ v`. -/
def digitSum_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "v" ∧
  σ.loc "s" + Int.ofNat (digitsSum (σ.loc "v").toNat) = Int.ofNat (digitsSum (σ₀.glob.vars "n").toNat)

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [digitSum_inv] })]

end LambdaHoare.Certs.Textbook.digitSum
