import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.RunLength

/-! The certificate of `runLength` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/runLength.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.runLength

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.RunLength

/-- The list the first `m` runs `(val[k], len[k])` stand for. -/
def runLength_decode (val len : List Int) (m : Nat) : List Int :=
  ((val.take m).zip (len.take m)).flatMap (fun vl => List.replicate vl.2.toNat vl.1)

/-- Outer loop: the first `m` runs decode to `a[0..i)`, their lengths are
    positive, adjacent values differ, and the next value differs from the last. -/
def runLength_inv : Inv := fun σ₀ σ =>
  let A := σ.glob.arrs "a"
  let n := σ.glob.vars "n"
  let val := σ.glob.arrs "val"
  let len := σ.glob.arrs "len"
  let m := σ.loc "m"
  let i := σ.loc "i"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ A = σ₀.glob.arrs "a" ∧ A.length = n.toNat ∧
  val.length = n.toNat ∧ len.length = n.toNat ∧
  0 ≤ m ∧ m ≤ i ∧ i ≤ n ∧
  runLength_decode val len m.toNat = A.take i.toNat ∧
  (∀ l ∈ len.take m.toNat, 1 ≤ l) ∧
  (∀ k : Nat, k + 1 < m.toNat → val[k]?.getD 0 ≠ val[k + 1]?.getD 0) ∧
  (0 < m → i < n → A[i.toNat]?.getD 0 ≠ val[m.toNat - 1]?.getD 0)

/-- Inner loop: the current run started at `i - cnt`, all its `cnt` cells equal `val[m]`. -/
def runLength_inv2 : Inv := fun σ₀ σ =>
  let A := σ.glob.arrs "a"
  let n := σ.glob.vars "n"
  let val := σ.glob.arrs "val"
  let len := σ.glob.arrs "len"
  let m := σ.loc "m"
  let i := σ.loc "i"
  let c := σ.loc "cnt"
  σ.glob.vars "n" = σ₀.glob.vars "n" ∧ A = σ₀.glob.arrs "a" ∧ A.length = n.toNat ∧
  val.length = n.toNat ∧ len.length = n.toNat ∧
  0 ≤ m ∧ 0 ≤ c ∧ m ≤ i - c ∧ i - c < n ∧ i ≤ n ∧
  runLength_decode val len m.toNat = A.take (i - c).toNat ∧
  (∀ l ∈ len.take m.toNat, 1 ≤ l) ∧
  (∀ k : Nat, k + 1 < m.toNat → val[k]?.getD 0 ≠ val[k + 1]?.getD 0) ∧
  (0 < m → val[m.toNat - 1]?.getD 0 ≠ val[m.toNat]?.getD 0) ∧
  A.take i.toNat = A.take (i - c).toNat ++ List.replicate c.toNat (val[m.toNat]?.getD 0) ∧
  (c = 0 → A[i.toNat]?.getD 0 = val[m.toNat]?.getD 0)

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [runLength_inv, runLength_inv2] })]

end LambdaHoare.Certs.Textbook.runLength
