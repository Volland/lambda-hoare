import LHL.Examples.Vcgen

/-! The certificate of `clampProg` (`LHL/Examples/Programs.lean:143`): `clamp`'s contract
`clampSpec`.  No loop, no invariant. -/

namespace LambdaHoare.Certs

open LHL LHL.Vcgen

def clampProg.cert : Annots :=
  [(⟨"clamp"⟩, { spec := LHL.Examples.clampSpec }),
   (⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩ })]

end LambdaHoare.Certs
