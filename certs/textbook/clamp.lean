import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.Clamp

/-! The certificate of `clamp` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/clamp.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.clamp

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.Clamp

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [] })]

end LambdaHoare.Certs.Textbook.clamp
