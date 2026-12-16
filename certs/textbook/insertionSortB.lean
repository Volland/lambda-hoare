import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.InsertionSortB

/-! The certificate of `insertionSortB` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/insertionSortB.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.insertionSortB

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.InsertionSortB

/-- The sorted prefix: `a[0..p)` is non-decreasing. -/
def insertionSortB_Pfx (p : Int) (l : List Int) : Prop :=
  ∀ i j : Nat, (j : Int) < p → i < j → j < l.length → l[i]?.getD 0 ≤ l[j]?.getD 0

/-- `a[0..p]` without the hole at `h` is non-decreasing. -/
def insertionSortB_Hole (p h : Int) (l : List Int) : Prop :=
  ∀ i j : Nat, (j : Int) ≤ p → i < j → (i : Int) ≠ h → (j : Int) ≠ h → l[i]?.getD 0 ≤ l[j]?.getD 0

/-- The cells of `(h, p]` exceed `key`. -/
def insertionSortB_Above (p h key : Int) (l : List Int) : Prop :=
  ∀ j : Nat, h < j → (j : Int) ≤ p → key < l[j]?.getD 0

/-- Outer loop. -/
def insertionSortB_inv : Inv := fun σ₀ σ =>
  let a := σ.glob.arrs "a"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ a.length = (σ₀.glob.arrs "a").length ∧
  a.Perm (σ₀.glob.arrs "a") ∧ 1 ≤ σ.loc "p" ∧ σ.loc "p" ≤ σ₀.glob.vars "n" + 1 ∧
  insertionSortB_Pfx (σ.loc "p") a

/-- Inner loop: the key is out, the hole is at `q + 1`. -/
def insertionSortB_inv2 : Inv := fun σ₀ σ =>
  let a := σ.glob.arrs "a"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ a.length = (σ₀.glob.arrs "a").length ∧
  1 ≤ σ.loc "p" ∧ σ.loc "p" < σ₀.glob.vars "n" ∧
  -1 ≤ σ.loc "q" ∧ σ.loc "q" ≤ σ.loc "p" - 1 ∧
  (a.set (σ.loc "q" + 1).toNat (σ.loc "key")).Perm (σ₀.glob.arrs "a") ∧
  insertionSortB_Hole (σ.loc "p") (σ.loc "q" + 1) a ∧
  insertionSortB_Above (σ.loc "p") (σ.loc "q" + 1) (σ.loc "key") a

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [insertionSortB_inv, insertionSortB_inv2] })]

end LambdaHoare.Certs.Textbook.insertionSortB
