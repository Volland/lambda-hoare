import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.RotateLeft

/-! The certificate of `rotateLeft` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/rotateLeft.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.rotateLeft

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.RotateLeft

/-- The loop invariant: `a` and the integers unchanged, `|b| = n`, `kk = k mod n`,
    `0 ≤ i ≤ n`, and `b[j] = a[(j + kk) mod n]` below `i`. -/
def rotateLeft_inv : Inv := fun σ₀ σ =>
  let a := σ₀.glob.arrs "a"
  let n := σ₀.glob.vars "n"
  σ.glob.vars = σ₀.glob.vars ∧ σ.glob.arrs "a" = a ∧ (σ.glob.arrs "b").length = n.toNat ∧
  σ.loc "kk" = σ₀.glob.vars "k" % n ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ n ∧
  ∀ j : Nat, (j : Int) < σ.loc "i" →
    (σ.glob.arrs "b")[j]?.getD 0 = a[((j + σ.loc "kk") % n).toNat]?.getD 0

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [rotateLeft_inv] })]

end LambdaHoare.Certs.Textbook.rotateLeft
