import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.HeapSort

/-! The certificate of `heapSort` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/heapSort.lean`:
its definitions, copied verbatim, and its loop invariants. Its 4 cuts are dropped: λHoare certificates hold no cut. -/

namespace LambdaHoare.Certs.Textbook.heapSort

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.HeapSort

/-- The heap property at node `i` within `[0, hi)`. -/
def heapSort_HeapAt (l : List Int) (i hi : Nat) : Prop :=
  (2 * i + 1 < hi → l[2 * i + 1]?.getD 0 ≤ l[i]?.getD 0) ∧
  (2 * i + 2 < hi → l[2 * i + 2]?.getD 0 ≤ l[i]?.getD 0)

/-- Sifting down from `r` within `[0, hi)`: a permutation of `A0`, a sorted tail `[hi, N)`
bounding the front, the heap property from `lo` except at `r`, and `r`'s children bounded by
`r`'s parent. -/
def heapSort_Sd (A0 : List Int) (N : Nat) (hi : Int) (lo : Nat) (l : List Int) (r : Int) : Prop :=
  0 ≤ hi ∧ hi.toNat ≤ N ∧ l.length = N ∧ (lo : Int) ≤ r ∧ l.Perm A0 ∧
  (∀ i j : Nat, hi.toNat ≤ i → i < j → j < N → l[i]?.getD 0 ≤ l[j]?.getD 0) ∧
  (∀ k j : Nat, k < hi.toNat → hi.toNat ≤ j → j < N → l[k]?.getD 0 ≤ l[j]?.getD 0) ∧
  (∀ i, lo ≤ i → i ≠ r.toNat → heapSort_HeapAt l i hi.toNat) ∧
  (∀ i, lo ≤ i → (2 * i + 1 = r.toNat ∨ 2 * i + 2 = r.toNat) →
    ∀ d, (d = 2 * r.toNat + 1 ∨ d = 2 * r.toNat + 2) → d < hi.toNat → l[d]?.getD 0 ≤ l[i]?.getD 0)

/-- `c` is the larger child of `r` within `[0, hi)`. -/
def heapSort_Child (l : List Int) (hi r c : Int) : Prop :=
  (c = 2 * r + 1 ∨ c = 2 * r + 2) ∧ c < hi ∧
  ∀ d, (d = 2 * r.toNat + 1 ∨ d = 2 * r.toNat + 2) → d < hi.toNat → l[d]?.getD 0 ≤ l[c.toNat]?.getD 0

/-- Building: the heap property holds from `h + 1`. -/
def heapSort_B (A0 : List Int) (N : Nat) (l : List Int) (h : Int) : Prop :=
  l.length = N ∧ l.Perm A0 ∧ -1 ≤ h ∧ h ≤ (N : Int) / 2 - 1 ∧
  ∀ i, (h + 1).toNat ≤ i → heapSort_HeapAt l i N

/-- Extracting: a heap on `[0, e]`, a sorted tail `(e, N)` bounding the front. -/
def heapSort_E (A0 : List Int) (N : Nat) (l : List Int) (e : Int) : Prop :=
  l.length = N ∧ l.Perm A0 ∧ -1 ≤ e ∧ e ≤ (N : Int) - 1 ∧
  (∀ i, heapSort_HeapAt l i (e.toNat + 1)) ∧
  (∀ i j : Nat, e.toNat + 1 ≤ i → i < j → j < N → l[i]?.getD 0 ≤ l[j]?.getD 0) ∧
  (∀ k j : Nat, k < e.toNat + 1 → e.toNat + 1 ≤ j → j < N → l[k]?.getD 0 ≤ l[j]?.getD 0)

/-- Loop 1 (build). -/
def heapSort_inv1 : Inv := fun σ₀ σ =>
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧
  heapSort_B (σ₀.glob.arrs "a") (σ₀.glob.vars "n").toNat (σ.glob.arrs "a") (σ.loc "h")

/-- Loop 2 (sift down from `h`), and the cut after its `IF`. -/
def heapSort_inv2 : Inv := fun σ₀ σ =>
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ 0 ≤ σ.loc "h" ∧ σ.loc "h" ≤ σ₀.glob.vars "n" / 2 - 1 ∧
  heapSort_Sd (σ₀.glob.arrs "a") (σ₀.glob.vars "n").toNat (σ₀.glob.vars "n") (σ.loc "h").toNat
    (σ.glob.arrs "a") (σ.loc "rt")

/-- The cut after loop 2's `WHEN`. -/
def heapSort_cut1 : Inv := fun σ₀ σ =>
  heapSort_inv2 σ₀ σ ∧ heapSort_Child (σ.glob.arrs "a") (σ₀.glob.vars "n") (σ.loc "rt") (σ.loc "c")

/-- Loop 3 (extract). -/
def heapSort_inv3 : Inv := fun σ₀ σ =>
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ σ.loc "h" < 0 ∧
  heapSort_E (σ₀.glob.arrs "a") (σ₀.glob.vars "n").toNat (σ.glob.arrs "a") (σ.loc "e")

/-- Loop 4 (sift down from the root), and the cut after its `IF`. -/
def heapSort_inv4 : Inv := fun σ₀ σ =>
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ σ.loc "h" < 0 ∧ 1 ≤ σ.loc "e" ∧
  σ.loc "e" ≤ σ₀.glob.vars "n" - 1 ∧
  heapSort_Sd (σ₀.glob.arrs "a") (σ₀.glob.vars "n").toNat (σ.loc "e") 0 (σ.glob.arrs "a") (σ.loc "rt")

/-- The cut after loop 4's `WHEN`. -/
def heapSort_cut3 : Inv := fun σ₀ σ =>
  heapSort_inv4 σ₀ σ ∧ heapSort_Child (σ.glob.arrs "a") (σ.loc "e") (σ.loc "rt") (σ.loc "c")

/-- The array with cells `i` and `j` swapped (the program's three assignments). -/
def heapSort_swp (l : List Int) (i j : Nat) : List Int :=
  (l.set i (l[j]?.getD 0)).set j (l[i]?.getD 0)

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [heapSort_inv1, heapSort_inv2, heapSort_inv3, heapSort_inv4] })]

end LambdaHoare.Certs.Textbook.heapSort
