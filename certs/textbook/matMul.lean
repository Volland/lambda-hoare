import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.MatMul

/-! The certificate of `matMul` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/matMul.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.matMul

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.MatMul

/-- The dot product of row `i` of `a` with column `j` of `b`, over the first `K` terms. -/
def matMul_dot (a b : List Int) (n i j : Int) (K : Nat) : Int :=
  ((List.range K).map (fun k : Nat =>
    a[(i * n + (k : Int)).toNat]?.getD 0 * b[((k : Int) * n + j).toNat]?.getD 0)).sum

/-- The outer invariant: integers, `a`, `b` unchanged, `|c| = n²`, `0 ≤ i ≤ n`, rows
    below `i` computed. -/
def matMul_inv : Inv := fun σ₀ σ =>
  let n := σ₀.glob.vars "n"
  let a := σ₀.glob.arrs "a"
  let b := σ₀.glob.arrs "b"
  σ.glob.vars = σ₀.glob.vars ∧ σ.glob.arrs "a" = a ∧ σ.glob.arrs "b" = b ∧
  (σ.glob.arrs "c").length = (n * n).toNat ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ n ∧
  ∀ i' j' : Int, 0 ≤ i' → i' < σ.loc "i" → 0 ≤ j' → j' < n →
    (σ.glob.arrs "c")[(i' * n + j').toNat]?.getD 0 = matMul_dot a b n i' j' n.toNat

/-- The middle invariant: as the outer one with `i < n`, `0 ≤ j ≤ n`, and the cells of
    row `i` below column `j` computed. -/
def matMul_inv2 : Inv := fun σ₀ σ =>
  let n := σ₀.glob.vars "n"
  let a := σ₀.glob.arrs "a"
  let b := σ₀.glob.arrs "b"
  σ.glob.vars = σ₀.glob.vars ∧ σ.glob.arrs "a" = a ∧ σ.glob.arrs "b" = b ∧
  (σ.glob.arrs "c").length = (n * n).toNat ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" < n ∧
  0 ≤ σ.loc "j" ∧ σ.loc "j" ≤ n ∧
  (∀ i' j' : Int, 0 ≤ i' → i' < σ.loc "i" → 0 ≤ j' → j' < n →
    (σ.glob.arrs "c")[(i' * n + j').toNat]?.getD 0 = matMul_dot a b n i' j' n.toNat) ∧
  ∀ j' : Int, 0 ≤ j' → j' < σ.loc "j" →
    (σ.glob.arrs "c")[(σ.loc "i" * n + j').toNat]?.getD 0 = matMul_dot a b n (σ.loc "i") j' n.toNat

/-- The inner invariant: as the middle one with `j < n`, `0 ≤ k ≤ n`, and `acc` the dot
    product over the first `k` terms. -/
def matMul_inv3 : Inv := fun σ₀ σ =>
  let n := σ₀.glob.vars "n"
  let a := σ₀.glob.arrs "a"
  let b := σ₀.glob.arrs "b"
  σ.glob.vars = σ₀.glob.vars ∧ σ.glob.arrs "a" = a ∧ σ.glob.arrs "b" = b ∧
  (σ.glob.arrs "c").length = (n * n).toNat ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" < n ∧
  0 ≤ σ.loc "j" ∧ σ.loc "j" < n ∧
  (∀ i' j' : Int, 0 ≤ i' → i' < σ.loc "i" → 0 ≤ j' → j' < n →
    (σ.glob.arrs "c")[(i' * n + j').toNat]?.getD 0 = matMul_dot a b n i' j' n.toNat) ∧
  (∀ j' : Int, 0 ≤ j' → j' < σ.loc "j" →
    (σ.glob.arrs "c")[(σ.loc "i" * n + j').toNat]?.getD 0 = matMul_dot a b n (σ.loc "i") j' n.toNat) ∧
  0 ≤ σ.loc "k" ∧ σ.loc "k" ≤ n ∧
  σ.loc "acc" = matMul_dot a b n (σ.loc "i") (σ.loc "j") (σ.loc "k").toNat

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [matMul_inv, matMul_inv2, matMul_inv3] })]

end LambdaHoare.Certs.Textbook.matMul
