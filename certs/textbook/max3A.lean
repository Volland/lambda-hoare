import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.Max3A

/-! The certificate of `max3A` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/max3A.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.max3A

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.Max3A

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [] })]

end LambdaHoare.Certs.Textbook.max3A
