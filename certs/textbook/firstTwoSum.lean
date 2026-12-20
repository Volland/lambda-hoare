import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.FirstTwoSum

/-! The certificate of `firstTwoSum` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/firstTwoSum.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.firstTwoSum

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.FirstTwoSum

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [] })]

end LambdaHoare.Certs.Textbook.firstTwoSum
