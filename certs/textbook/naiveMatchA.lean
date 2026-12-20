import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.NaiveMatchA

/-! The certificate of `naiveMatchA` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/naiveMatchA.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.naiveMatchA

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.NaiveMatchA

/-- The outer invariant: globals unchanged, `0 ≤ i`; either nothing found and no
    occurrence below `i`, or `at < i` is the first occurrence. -/
def naiveMatchA_inv : Inv := fun σ₀ σ =>
  let t := σ₀.glob.arrs "t"
  let p := σ₀.glob.arrs "p"
  σ.glob = σ₀.glob ∧ 0 ≤ σ.loc "i" ∧
  ((σ.loc "at" = -1 ∧ ∀ j : Nat, (j : Int) < σ.loc "i" → ¬ OccursAt t p j) ∨
   (0 ≤ σ.loc "at" ∧ σ.loc "at" < σ.loc "i" ∧ OccursAt t p (σ.loc "at").toNat ∧
     ∀ j : Nat, (j : Int) < σ.loc "at" → ¬ OccursAt t p j))

/-- The inner invariant: as the outer one with nothing found and `i ≤ n - m`,
    `0 ≤ j ≤ m`; `bad = 0` means `p[0..j)` matches at `i`, otherwise some position of
    `p` mismatches. -/
def naiveMatchA_inv2 : Inv := fun σ₀ σ =>
  let t := σ₀.glob.arrs "t"
  let p := σ₀.glob.arrs "p"
  σ.glob = σ₀.glob ∧ σ.loc "at" = -1 ∧ 0 ≤ σ.loc "i" ∧
  σ.loc "i" ≤ σ₀.glob.vars "n" - σ₀.glob.vars "m" ∧
  (∀ j : Nat, (j : Int) < σ.loc "i" → ¬ OccursAt t p j) ∧
  0 ≤ σ.loc "j" ∧ σ.loc "j" ≤ σ₀.glob.vars "m" ∧
  (σ.loc "bad" = 0 → ∀ k : Nat, (k : Int) < σ.loc "j" →
    t[(σ.loc "i").toNat + k]?.getD 0 = p[k]?.getD 0) ∧
  (σ.loc "bad" ≠ 0 → ∃ k : Nat, (k : Int) < σ₀.glob.vars "m" ∧
    t[(σ.loc "i").toNat + k]?.getD 0 ≠ p[k]?.getD 0)

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [naiveMatchA_inv, naiveMatchA_inv2] })]

end LambdaHoare.Certs.Textbook.naiveMatchA
