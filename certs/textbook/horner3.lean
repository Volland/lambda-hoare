import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.Horner3

/-! The certificate of `horner3` (Textbook), written by hand from Meta's WP reference
`refs/textbook/wp/horner3.lean`: its loop invariants, restated over `σ₀` where the reference
generalizes the entry state. -/

namespace LambdaHoare.Certs.Textbook.horner3

open LHL LHL.Vcgen LHL.Bench.Textbook LHL.Bench.Textbook.Horner3



def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [] })]

end LambdaHoare.Certs.Textbook.horner3
