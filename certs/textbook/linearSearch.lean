import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.LinearSearch

/-! The certificate of `linearSearch` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/linearSearch.lean`:
its definitions, copied verbatim, and its loop invariants. Its 1 cut are dropped: λHoare certificates hold no cut. -/

namespace LambdaHoare.Certs.Textbook.linearSearch

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.LinearSearch

/-- `idx` answers the search of `key` in `a[0..i)`: `-1` when absent, else the first index. -/
def linearSearch_P (a : List Int) (key i idx : Int) : Prop :=
  (idx = -1 ∧ ∀ k : Nat, (k : Int) < i → a[k]?.getD 0 ≠ key) ∨
  (0 ≤ idx ∧ idx < i ∧ a[idx.toNat]?.getD 0 = key ∧ ∀ k : Nat, (k : Int) < idx → a[k]?.getD 0 ≠ key)

/-- The loop invariant: `a` unchanged, `0 ≤ i ≤ n`, `idx` answers the search in `a[0..i)`. -/
def linearSearch_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧
  linearSearch_P (σ₀.glob.arrs "a") (σ₀.glob.vars "key") (σ.loc "i") (σ.loc "idx")

/-- After the conditional: `idx` answers the search in `a[0..i]`. -/
def linearSearch_cut : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" < σ₀.glob.vars "n" ∧
  linearSearch_P (σ₀.glob.arrs "a") (σ₀.glob.vars "key") (σ.loc "i" + 1) (σ.loc "idx")

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [linearSearch_inv] })]

end LambdaHoare.Certs.Textbook.linearSearch
