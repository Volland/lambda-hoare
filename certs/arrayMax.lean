import LHL.Examples.Vcgen

/-! The certificate of `arrayMax` (`LHL/Examples/Programs.lean:55`): LHL's own VCGen invariant
`maxInv` (`LHL/Examples/Vcgen.lean:72`) for its one loop, nothing else.  `main`'s `spec` is not
read: the goal's spec is used. -/

namespace LambdaHoare.Certs

open LHL LHL.Vcgen

/-- One invariant, the VCGen arm's. -/
def arrayMax.cert : Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [LHL.Vcgen.Examples.maxInv] })]

end LambdaHoare.Certs

namespace LambdaHoare.Certs

open LHL LHL.Vcgen

/-- A wrong invariant: `m` stays `0`.  False at the first loop head whenever `a[0] ≠ 0`. -/
def arrayMax.wrongInv : Inv := fun σ₀ σ => σ.loc "i" ≤ σ₀.glob.vars "n" ∧ σ.loc "m" = 0

/-- Two candidates for `main`'s loop, the wrong one first. -/
def arrayMax.candidates : List (PName × List ProcAnn) :=
  [(⟨"main"⟩, [{ spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [arrayMax.wrongInv] },
               { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [LHL.Vcgen.Examples.maxInv] }])]

/-- Only wrong candidates. -/
def arrayMax.badCandidates : List (PName × List ProcAnn) :=
  [(⟨"main"⟩, [{ spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [arrayMax.wrongInv] },
               { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [] }])]

end LambdaHoare.Certs
