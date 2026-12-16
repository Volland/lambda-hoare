import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.AbsValA

/-! The certificate of `absValA` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/absValA.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.absValA

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.AbsValA

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [] })]

end LambdaHoare.Certs.Textbook.absValA
