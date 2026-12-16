import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.ReverseInPlaceB

/-! The certificate of `reverseInPlaceB` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/reverseInPlaceB.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.reverseInPlaceB

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.ReverseInPlaceB

/-- The loop invariant: `lo + hi = n - 1`, `0 ≤ lo ≤ hi + 1`, the outer cells swapped, the middle untouched. -/
def reverseInPlaceB_inv : Inv := fun σ₀ σ =>
  let a₀ := σ₀.glob.arrs "a"
  let a := σ.glob.arrs "a"
  σ.glob.vars = σ₀.glob.vars ∧ a.length = a₀.length ∧
  σ.loc "lo" + σ.loc "hi" = σ₀.glob.vars "n" - 1 ∧ 0 ≤ σ.loc "lo" ∧
  σ.loc "lo" ≤ σ.loc "hi" + 1 ∧
  (∀ k : Nat, (k : Int) < σ.loc "lo" → a[k]?.getD 0 = a₀[a₀.length - 1 - k]?.getD 0) ∧
  (∀ k : Nat, σ.loc "hi" < k → k < a₀.length → a[k]?.getD 0 = a₀[a₀.length - 1 - k]?.getD 0) ∧
  (∀ k : Nat, σ.loc "lo" ≤ k → (k : Int) ≤ σ.loc "hi" → a[k]?.getD 0 = a₀[k]?.getD 0)

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [reverseInPlaceB_inv] })]

end LambdaHoare.Certs.Textbook.reverseInPlaceB
