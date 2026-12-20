import LHL.Examples.Vcgen
import Specs

/-! The certificate of `searchProg` (`LHL/Examples/Programs.lean:230`): `find`'s contract
`findSpec` (`tests/Specs.lean`) and the invariant of its one loop: `i` stays in `[0, n]` and no
index below `i` holds `x`.  The frame adds that `x` and the globals keep their entry values. -/

namespace LambdaHoare.Certs

open LHL LHL.Vcgen

/-- `0 ≤ i ≤ n` and `x` is not in `a[0..i)`. -/
def findInv : Inv := fun _ σ =>
  0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ.glob.vars "n" ∧
    ∀ k : Nat, (k : Int) < σ.loc "i" → (σ.glob.arrs "a")[k]? ≠ some (σ.loc "x")

def searchProg.cert : Annots :=
  [(⟨"find"⟩, { spec := LambdaHoare.Specs.findSpec, invs := [findInv] }),
   (⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩ })]

end LambdaHoare.Certs
