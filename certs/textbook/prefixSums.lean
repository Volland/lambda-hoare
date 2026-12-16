import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.PrefixSums

/-! The certificate of `prefixSums` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/prefixSums.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.prefixSums

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.PrefixSums

/-- The loop invariant: `n` and `a` unchanged, `|p| = |a| = n`, `1 ≤ i ≤ n`, `p[k]` is the sum
of `a[0..k]` for `k < i`. -/
def prefixSums_inv : Inv := fun σ₀ σ =>
  let n := σ.glob.vars "n"
  let a := σ.glob.arrs "a"
  let p := σ.glob.arrs "p"
  n = σ₀.glob.vars "n" ∧ a = σ₀.glob.arrs "a" ∧ p.length = n.toNat ∧ a.length = n.toNat ∧
  1 ≤ σ.loc "i" ∧ σ.loc "i" ≤ n ∧
  ∀ k : Nat, (k : Int) < σ.loc "i" → p[k]?.getD 0 = (a.take (k + 1)).sum

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [prefixSums_inv] })]

end LambdaHoare.Certs.Textbook.prefixSums
