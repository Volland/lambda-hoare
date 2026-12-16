import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.FibIter

/-! The certificate of `fibIter` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/fibIter.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.fibIter

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.FibIter

/-- The loop invariant: `(p, c)` is the Fibonacci pair at `i - 1`, `1 ≤ i ≤ n`. -/
def fibIter_inv : Inv := fun σ₀ σ =>
  σ.glob = σ₀.glob ∧ 1 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧
  σ.loc "p" = ((fibPair ((σ.loc "i").toNat - 1)).1 : Int) ∧
  σ.loc "c" = ((fibPair ((σ.loc "i").toNat - 1)).2 : Int)

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [fibIter_inv] })]

end LambdaHoare.Certs.Textbook.fibIter
