import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.BinarySearchA

/-! The certificate of `binarySearchA` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/binarySearchA.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.binarySearchA

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.BinarySearchA

/-- The loop invariant: globals unchanged, `0 ≤ lo`, `hi < n`; either `idx = -1` and
    every hit lies in `[lo, hi]`, or `idx` is a hit. -/
def binarySearchA_inv : Inv := fun σ₀ σ =>
  let a := σ₀.glob.arrs "a"
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "lo" ∧ σ.loc "hi" < σ₀.glob.vars "n" ∧
  ((σ.loc "idx" = -1 ∧ ∀ k : Nat, k < a.length → a[k]?.getD 0 = σ₀.glob.vars "key" →
      σ.loc "lo" ≤ k ∧ (k : Int) ≤ σ.loc "hi") ∨
   (0 ≤ σ.loc "idx" ∧ (σ.loc "idx").toNat < a.length ∧
      a[(σ.loc "idx").toNat]?.getD 0 = σ₀.glob.vars "key"))

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [binarySearchA_inv] })]

end LambdaHoare.Certs.Textbook.binarySearchA
