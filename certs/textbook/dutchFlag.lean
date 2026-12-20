import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.DutchFlag

/-! The certificate of `dutchFlag` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/dutchFlag.lean`:
its definitions, copied verbatim, and its loop invariants. Its 2 cuts are dropped: λHoare certificates hold no cut. -/

namespace LambdaHoare.Certs.Textbook.dutchFlag

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.DutchFlag

/-- The three regions `[0, lo)`, `[lo, mid)`, `(hi, n)` hold 0s, 1s, 2s; every cell is in `[0, 2]`. -/
def dutchFlag_Regions (lo mid hi n : Int) (l : List Int) : Prop :=
  (∀ k : Nat, (k : Int) < lo → l[k]?.getD 0 = 0) ∧
  (∀ k : Nat, lo ≤ k → (k : Int) < mid → l[k]?.getD 0 = 1) ∧
  (∀ k : Nat, hi < k → (k : Int) < n → l[k]?.getD 0 = 2) ∧
  (∀ k : Nat, k < l.length → 0 ≤ l[k]?.getD 0 ∧ l[k]?.getD 0 ≤ 2)

/-- The loop invariant. -/
def dutchFlag_inv : Inv := fun σ₀ σ =>
  let a := σ.glob.arrs "a"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ a.length = (σ₀.glob.arrs "a").length ∧
  a.Perm (σ₀.glob.arrs "a") ∧ 0 ≤ σ.loc "lo" ∧ σ.loc "lo" ≤ σ.loc "mid" ∧
  σ.loc "mid" ≤ σ.loc "hi" + 1 ∧ σ.loc "hi" < σ₀.glob.vars "n" ∧
  dutchFlag_Regions (σ.loc "lo") (σ.loc "mid") (σ.loc "hi") (σ₀.glob.vars "n") a

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [dutchFlag_inv] })]

end LambdaHoare.Certs.Textbook.dutchFlag
