import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.SelectionSortB

/-! The certificate of `selectionSortB` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/selectionSortB.lean`:
its definitions, copied verbatim, and its loop invariants. Its 1 cut are dropped: λHoare certificates hold no cut. -/

namespace LambdaHoare.Certs.Textbook.selectionSortB

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.SelectionSortB

/-- The placed prefix: every cell of `a[0..p)` is at most every later cell. -/
def selectionSortB_Part (p : Int) (l : List Int) : Prop :=
  ∀ i j : Nat, (i : Int) < p → i < j → j < l.length → l[i]?.getD 0 ≤ l[j]?.getD 0

/-- `a[mn]` is the minimum of `a[p..q)`. -/
def selectionSortB_Min (p mn q : Int) (l : List Int) : Prop :=
  ∀ k : Nat, p ≤ k → (k : Int) < q → l[mn.toNat]?.getD 0 ≤ l[k]?.getD 0

/-- Outer loop. -/
def selectionSortB_inv : Inv := fun σ₀ σ =>
  let a := σ.glob.arrs "a"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ a.length = (σ₀.glob.arrs "a").length ∧
  a.Perm (σ₀.glob.arrs "a") ∧ 0 ≤ σ.loc "p" ∧ σ.loc "p" ≤ σ₀.glob.vars "n" ∧
  selectionSortB_Part (σ.loc "p") a

/-- Inner loop: the minimum of `a[p..q)` is at `mn`. -/
def selectionSortB_inv2 : Inv := fun σ₀ σ =>
  let a := σ.glob.arrs "a"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ a.length = (σ₀.glob.arrs "a").length ∧
  a.Perm (σ₀.glob.arrs "a") ∧ 0 ≤ σ.loc "p" ∧ σ.loc "p" < σ₀.glob.vars "n" ∧
  σ.loc "p" ≤ σ.loc "mn" ∧ σ.loc "mn" < σ.loc "q" ∧ σ.loc "q" ≤ σ₀.glob.vars "n" ∧
  selectionSortB_Part (σ.loc "p") a ∧ selectionSortB_Min (σ.loc "p") (σ.loc "mn") (σ.loc "q") a

/-- After the comparison with `a[q]`: the minimum of `a[p..q]` is at `mn`. -/
def selectionSortB_cut : Inv := fun σ₀ σ =>
  let a := σ.glob.arrs "a"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ a.length = (σ₀.glob.arrs "a").length ∧
  a.Perm (σ₀.glob.arrs "a") ∧ 0 ≤ σ.loc "p" ∧ σ.loc "p" < σ₀.glob.vars "n" ∧
  σ.loc "p" ≤ σ.loc "mn" ∧ σ.loc "mn" ≤ σ.loc "q" ∧ σ.loc "q" < σ₀.glob.vars "n" ∧
  selectionSortB_Part (σ.loc "p") a ∧
  selectionSortB_Min (σ.loc "p") (σ.loc "mn") (σ.loc "q" + 1) a

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [selectionSortB_inv, selectionSortB_inv2] })]

end LambdaHoare.Certs.Textbook.selectionSortB
