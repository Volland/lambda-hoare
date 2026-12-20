import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.Median3

/-! The certificate of `median3` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/median3.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.median3

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.Median3

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [] })]

end LambdaHoare.Certs.Textbook.median3
