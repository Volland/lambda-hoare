import LHL.Examples.Vcgen

/-! The certificate of `factProg` (`LHL/Examples/Programs.lean:111`): `fact`'s contract `factSpec`
(`LHL/Examples/Programs.lean:120`), by which its recursive call is proved.  No loop, no
invariant. -/

namespace LambdaHoare.Certs

open LHL LHL.Vcgen

def factProg.cert : Annots :=
  [(⟨"fact"⟩, { spec := LHL.Examples.factSpec }),
   (⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩ })]

end LambdaHoare.Certs
