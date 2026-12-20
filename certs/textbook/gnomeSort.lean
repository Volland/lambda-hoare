import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.GnomeSort

/-! The certificate of `gnomeSort` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/gnomeSort.lean`:
its definitions, copied verbatim, and its loop invariants. Its 1 cut are dropped: λHoare certificates hold no cut. -/

namespace LambdaHoare.Certs.Textbook.gnomeSort

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.GnomeSort

/-- The sorted prefix: `a[0..p)` is non-decreasing. -/
def gnomeSort_Pfx (p : Int) (l : List Int) : Prop :=
  ∀ i j : Nat, i < j → (j : Int) < p → l[i]?.getD 0 ≤ l[j]?.getD 0

/-- The loop invariant. -/
def gnomeSort_inv : Inv := fun σ₀ σ =>
  let a := σ.glob.arrs "a"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ a.length = (σ₀.glob.arrs "a").length ∧
  a.Perm (σ₀.glob.arrs "a") ∧ 0 ≤ σ.loc "p" ∧ σ.loc "p" ≤ σ₀.glob.vars "n" ∧
  gnomeSort_Pfx (σ.loc "p") a

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [gnomeSort_inv] })]

end LambdaHoare.Certs.Textbook.gnomeSort
