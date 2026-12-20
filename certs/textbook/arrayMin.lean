import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.ArrayMin

/-! The certificate of `arrayMin` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/arrayMin.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.arrayMin

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.ArrayMin

/-- The loop invariant: `a` unchanged, `1 ≤ i ≤ n`, `m` is below `a[0..i)` and an element of `a`. -/
def arrayMin_inv : Inv := fun σ₀ σ =>
  let a := σ₀.glob.arrs "a"
  σ.glob = σ₀.glob ∧ 1 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧
  (∀ k : Nat, (k : Int) < σ.loc "i" → σ.loc "m" ≤ a[k]?.getD 0) ∧ σ.loc "m" ∈ a

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [arrayMin_inv] })]

end LambdaHoare.Certs.Textbook.arrayMin
