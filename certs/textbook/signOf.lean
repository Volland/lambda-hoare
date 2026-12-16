import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.SignOf

/-! The certificate of `signOf` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/signOf.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.signOf

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.SignOf

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [] })]

end LambdaHoare.Certs.Textbook.signOf
