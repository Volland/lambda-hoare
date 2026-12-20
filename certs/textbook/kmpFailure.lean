import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.KmpFailure

/-! The certificate of `kmpFailure` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/kmpFailure.lean`:
its definitions, copied verbatim, and its loop invariants. Its 1 cut are dropped: λHoare certificates hold no cut. -/

namespace LambdaHoare.Certs.Textbook.kmpFailure

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.KmpFailure

/-- `L` is the longest border of `p[0..i]`. -/
def kmpFailure_IsFail (p : List Int) (i L : Nat) : Prop :=
  Border p i L ∧ ∀ L', L < L' → L' ≤ i → ¬ Border p i L'

/-- `k` is a border of `p[0..i-1]`, and no longer border extends by `p[i]`. -/
def kmpFailure_Fallback (p : List Int) (i k : Nat) : Prop :=
  Border p (i - 1) k ∧
    ∀ L', k < L' → L' ≤ i - 1 → Border p (i - 1) L' → p[L']?.getD 0 ≠ p[i]?.getD 0

/-- The outer loop: `f[0..i)` holds the failure values, `kk = f[i - 1]`. -/
def kmpFailure_inv : Inv := fun σ₀ σ =>
  let P := σ.glob.arrs "p"
  let F := σ.glob.arrs "f"
  let m := σ.glob.vars "m"
  let i := σ.loc "i"
  m = σ₀.glob.vars "m" ∧ P = σ₀.glob.arrs "p" ∧ P.length = m.toNat ∧ F.length = m.toNat ∧
  1 ≤ i ∧ i ≤ m ∧ σ.loc "kk" = F[i.toNat - 1]?.getD 0 ∧
  ∀ j < i.toNat, 0 ≤ F[j]?.getD 0 ∧ kmpFailure_IsFail P j (F[j]?.getD 0).toNat

/-- The fallback loop: `kk` is a fallback border for position `i`. -/
def kmpFailure_inv2 : Inv := fun σ₀ σ =>
  let P := σ.glob.arrs "p"
  let F := σ.glob.arrs "f"
  let m := σ.glob.vars "m"
  let i := σ.loc "i"
  m = σ₀.glob.vars "m" ∧ P = σ₀.glob.arrs "p" ∧ P.length = m.toNat ∧ F.length = m.toNat ∧
  1 ≤ i ∧ i < m ∧ 0 ≤ σ.loc "kk" ∧
  (∀ j < i.toNat, 0 ≤ F[j]?.getD 0 ∧ kmpFailure_IsFail P j (F[j]?.getD 0).toNat) ∧
  kmpFailure_Fallback P i.toNat (σ.loc "kk").toNat

/-- After the test: `kk` is the failure value of position `i`. -/
def kmpFailure_cut : Inv := fun σ₀ σ =>
  let P := σ.glob.arrs "p"
  let F := σ.glob.arrs "f"
  let m := σ.glob.vars "m"
  let i := σ.loc "i"
  m = σ₀.glob.vars "m" ∧ P = σ₀.glob.arrs "p" ∧ P.length = m.toNat ∧ F.length = m.toNat ∧
  1 ≤ i ∧ i < m ∧ 0 ≤ σ.loc "kk" ∧
  (∀ j < i.toNat, 0 ≤ F[j]?.getD 0 ∧ kmpFailure_IsFail P j (F[j]?.getD 0).toNat) ∧
  kmpFailure_IsFail P i.toNat (σ.loc "kk").toNat

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [kmpFailure_inv, kmpFailure_inv2] })]

end LambdaHoare.Certs.Textbook.kmpFailure
