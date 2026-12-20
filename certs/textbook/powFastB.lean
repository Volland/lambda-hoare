import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.PowFastB

/-! The certificate of `powFastB` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/powFastB.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.powFastB

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.PowFastB

/-- The loop invariant: `r · bb^ee = b^e`, `0 ≤ ee`. -/
def powFastB_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "ee" ∧
  σ.loc "r" * σ.loc "bb" ^ (σ.loc "ee").toNat = σ₀.glob.vars "b" ^ (σ₀.glob.vars "e").toNat

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [powFastB_inv] })]

end LambdaHoare.Certs.Textbook.powFastB
