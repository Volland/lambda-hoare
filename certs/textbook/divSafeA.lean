import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.DivSafeA

/-! The certificate of `divSafeA` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/divSafeA.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.divSafeA

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.DivSafeA

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [] })]

end LambdaHoare.Certs.Textbook.divSafeA
