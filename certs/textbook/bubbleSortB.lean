import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.BubbleSortB

/-! The certificate of `bubbleSortB` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/bubbleSortB.lean`:
its definitions, copied verbatim, and its loop invariants. Its 1 cut are dropped: λHoare certificates hold no cut. -/

namespace LambdaHoare.Certs.Textbook.bubbleSortB

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.BubbleSortB

/-- The finished suffix: every cell before a cell of `[n - p, n)` is at most it. -/
def bubbleSortB_Suf (n p : Int) (l : List Int) : Prop :=
  ∀ i j : Nat, (j : Int) < n → n - p ≤ j → i < j → l[i]?.getD 0 ≤ l[j]?.getD 0

/-- `a[q]` is the maximum of `a[0..q]`. -/
def bubbleSortB_Bub (q : Int) (l : List Int) : Prop :=
  ∀ k : Nat, (k : Int) ≤ q → l[k]?.getD 0 ≤ l[q.toNat]?.getD 0

/-- Outer loop. -/
def bubbleSortB_inv : Inv := fun σ₀ σ =>
  let a := σ.glob.arrs "a"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ a.length = (σ₀.glob.arrs "a").length ∧
  a.Perm (σ₀.glob.arrs "a") ∧ 0 ≤ σ.loc "p" ∧ σ.loc "p" ≤ σ₀.glob.vars "n" ∧
  bubbleSortB_Suf (σ₀.glob.vars "n") (σ.loc "p") a

/-- Inner loop: one bubbling pass, `a[q]` is the maximum so far. -/
def bubbleSortB_inv2 : Inv := fun σ₀ σ =>
  let a := σ.glob.arrs "a"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ a.length = (σ₀.glob.arrs "a").length ∧
  a.Perm (σ₀.glob.arrs "a") ∧ 0 ≤ σ.loc "p" ∧ σ.loc "p" < σ₀.glob.vars "n" ∧
  0 ≤ σ.loc "q" ∧ σ.loc "q" ≤ σ₀.glob.vars "n" - 1 - σ.loc "p" ∧
  bubbleSortB_Suf (σ₀.glob.vars "n") (σ.loc "p") a ∧ bubbleSortB_Bub (σ.loc "q") a

/-- After the compare-and-swap at `q`: `a[q + 1]` is the maximum of `a[0..q + 1]`. -/
def bubbleSortB_cut : Inv := fun σ₀ σ =>
  let a := σ.glob.arrs "a"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ a.length = (σ₀.glob.arrs "a").length ∧
  a.Perm (σ₀.glob.arrs "a") ∧ 0 ≤ σ.loc "p" ∧ σ.loc "p" < σ₀.glob.vars "n" ∧
  0 ≤ σ.loc "q" ∧ σ.loc "q" < σ₀.glob.vars "n" - 1 - σ.loc "p" ∧
  bubbleSortB_Suf (σ₀.glob.vars "n") (σ.loc "p") a ∧ bubbleSortB_Bub (σ.loc "q" + 1) a

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [bubbleSortB_inv, bubbleSortB_inv2] })]

end LambdaHoare.Certs.Textbook.bubbleSortB
