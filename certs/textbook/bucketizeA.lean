import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.BucketizeA

/-! The certificate of `bucketizeA` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/bucketizeA.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.bucketizeA

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.BucketizeA

/-- The zeroing loop: globals but `c` unchanged, `|c| = b`, `0 ≤ j ≤ b`, `c[0..j) = 0`. -/
def bucketizeA_inv : Inv := fun σ₀ σ =>
  σ.glob.vars = σ₀.glob.vars ∧ σ.glob.arrs "a" = σ₀.glob.arrs "a" ∧
  (σ.glob.arrs "c").length = (σ₀.glob.vars "b").toNat ∧
  0 ≤ σ.loc "j" ∧ σ.loc "j" ≤ σ₀.glob.vars "b" ∧
  ∀ k : Nat, (k : Int) < σ.loc "j" → (σ.glob.arrs "c")[k]?.getD 0 = 0

/-- The counting loop: as above, `0 ≤ i ≤ n`, and `c[j]` counts the entries of `a[0..i)`
    with residue `j`. -/
def bucketizeA_inv2 : Inv := fun σ₀ σ =>
  let b := σ₀.glob.vars "b"
  σ.glob.vars = σ₀.glob.vars ∧ σ.glob.arrs "a" = σ₀.glob.arrs "a" ∧
  (σ.glob.arrs "c").length = b.toNat ∧
  0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ σ₀.glob.vars "n" ∧
  ∀ j : Nat, j < b.toNat → (σ.glob.arrs "c")[j]?.getD 0 =
    Int.ofNat (((σ₀.glob.arrs "a").take (σ.loc "i").toNat).countP (fun x => x % b == Int.ofNat j))

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [bucketizeA_inv, bucketizeA_inv2] })]

end LambdaHoare.Certs.Textbook.bucketizeA
