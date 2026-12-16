import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.SwapIdxA

/-! The certificate of `swapIdxA` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/swapIdxA.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.swapIdxA

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.SwapIdxA

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [] })]

end LambdaHoare.Certs.Textbook.swapIdxA
