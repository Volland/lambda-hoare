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
