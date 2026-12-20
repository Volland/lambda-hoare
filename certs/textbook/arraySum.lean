import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.ArraySum

/-! The certificate of `arraySum` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/arraySum.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.arraySum

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.ArraySum

/-- The loop invariant: `a` unchanged, `0 ≤ i ≤ n`, `s` is the sum of `a[0..i)`. -/
def arraySum_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧
  σ.loc "s" = ((σ₀.glob.arrs "a").take (σ.loc "i").toNat).sum

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [arraySum_inv] })]

end LambdaHoare.Certs.Textbook.arraySum
