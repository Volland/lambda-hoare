import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.MatElemA

/-! The certificate of `matElemA` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/matElemA.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.matElemA

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.MatElemA

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [] })]

end LambdaHoare.Certs.Textbook.matElemA
