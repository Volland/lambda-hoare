import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.ArrayMaxB

/-! The certificate of `arrayMaxB` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/arrayMaxB.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.arrayMaxB

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.ArrayMaxB

/-- The loop invariant: `a` unchanged, `1 ≤ i ≤ n`, `m` bounds `a[0..i)` and is an element of `a`. -/
def arrayMaxB_inv : Inv := fun σ₀ σ =>
  let a := σ₀.glob.arrs "a"
  σ.glob = σ₀.glob ∧ 1 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧
  (∀ k : Nat, (k : Int) < σ.loc "i" → a[k]?.getD 0 ≤ σ.loc "m") ∧ σ.loc "m" ∈ a

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [arrayMaxB_inv] })]

end LambdaHoare.Certs.Textbook.arrayMaxB
