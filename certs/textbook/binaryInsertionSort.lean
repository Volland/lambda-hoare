import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.BinaryInsertionSort

/-! The certificate of `binaryInsertionSort` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/binaryInsertionSort.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.binaryInsertionSort

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.BinaryInsertionSort

/-- The sorted prefix: `a[0..p)` is non-decreasing. -/
def binaryInsertionSort_Pfx (p : Int) (l : List Int) : Prop :=
  ∀ i j : Nat, (j : Int) < p → i < j → j < l.length → l[i]?.getD 0 ≤ l[j]?.getD 0

/-- `a[0..p]` without the hole at `h` is non-decreasing. -/
def binaryInsertionSort_Hole (p h : Int) (l : List Int) : Prop :=
  ∀ i j : Nat, (j : Int) ≤ p → i < j → (i : Int) ≠ h → (j : Int) ≠ h → l[i]?.getD 0 ≤ l[j]?.getD 0

/-- The cells of `[0, lo)` are at most `key`. -/
def binaryInsertionSort_Left (lo key : Int) (l : List Int) : Prop :=
  ∀ k : Nat, (k : Int) < lo → l[k]?.getD 0 ≤ key

/-- The cells of `[lo, p]` other than the hole `h` exceed `key`. -/
def binaryInsertionSort_Right (lo p h key : Int) (l : List Int) : Prop :=
  ∀ k : Nat, lo ≤ k → (k : Int) ≤ p → (k : Int) ≠ h → key < l[k]?.getD 0

/-- Outer loop. -/
def binaryInsertionSort_inv : Inv := fun σ₀ σ =>
  let a := σ.glob.arrs "a"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ a.length = (σ₀.glob.arrs "a").length ∧
  a.Perm (σ₀.glob.arrs "a") ∧ 1 ≤ σ.loc "p" ∧ σ.loc "p" ≤ σ₀.glob.vars "n" + 1 ∧
  binaryInsertionSort_Pfx (σ.loc "p") a

/-- The binary search: `a[0..lo)` at most `key`, `a[hi..p)` above it. -/
def binaryInsertionSort_inv2 : Inv := fun σ₀ σ =>
  let a := σ.glob.arrs "a"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ a.length = (σ₀.glob.arrs "a").length ∧
  a.Perm (σ₀.glob.arrs "a") ∧ 1 ≤ σ.loc "p" ∧ σ.loc "p" < σ₀.glob.vars "n" ∧
  binaryInsertionSort_Pfx (σ.loc "p") a ∧ σ.loc "key" = a[(σ.loc "p").toNat]?.getD 0 ∧
  0 ≤ σ.loc "lo" ∧ σ.loc "lo" ≤ σ.loc "hi" ∧ σ.loc "hi" ≤ σ.loc "p" ∧
  binaryInsertionSort_Left (σ.loc "lo") (σ.loc "key") a ∧
  (∀ k : Nat, σ.loc "hi" ≤ k → (k : Int) < σ.loc "p" → σ.loc "key" < a[k]?.getD 0)

/-- The shift: the hole moves down from `p` to `lo`. -/
def binaryInsertionSort_inv3 : Inv := fun σ₀ σ =>
  let a := σ.glob.arrs "a"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ a.length = (σ₀.glob.arrs "a").length ∧
  1 ≤ σ.loc "p" ∧ σ.loc "p" < σ₀.glob.vars "n" ∧
  0 ≤ σ.loc "lo" ∧ σ.loc "lo" ≤ σ.loc "q" ∧ σ.loc "q" ≤ σ.loc "p" ∧
  (a.set (σ.loc "q").toNat (σ.loc "key")).Perm (σ₀.glob.arrs "a") ∧
  binaryInsertionSort_Hole (σ.loc "p") (σ.loc "q") a ∧
  binaryInsertionSort_Left (σ.loc "lo") (σ.loc "key") a ∧
  binaryInsertionSort_Right (σ.loc "lo") (σ.loc "p") (σ.loc "q") (σ.loc "key") a

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [binaryInsertionSort_inv, binaryInsertionSort_inv2, binaryInsertionSort_inv3] })]

end LambdaHoare.Certs.Textbook.binaryInsertionSort
