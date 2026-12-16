import LHL.Vcgen.VcgenHelpers
import LHL.Bench.Textbook.Sieve

/-! The certificate of `sieve` (Textbook), extracted by `bench/extract_certs.py` from `refs/textbook/vcgen/sieve.lean`:
its definitions, copied verbatim, and its loop invariants. -/

namespace LambdaHoare.Certs.Textbook.sieve

open LHL LHL.Bench.Textbook

open LHL.Vcgen LHL.Bench.Textbook.Sieve

/-- `i` has a divisor `d` with `2 ≤ d < p` and `d² ≤ i`: the sieve struck it before `p`. -/
def sieve_Struck (p i : Int) : Prop := ∃ d, 2 ≤ d ∧ d < p ∧ d ∣ i ∧ d * d ≤ i

/-- The initialising loop: `isP[0..i)` all `1`. -/
def sieve_inv1 : Inv := fun σ₀ σ =>
  let N := σ.glob.vars "n"
  let P := σ.glob.arrs "isP"
  N = σ₀.glob.vars "n" ∧ 2 ≤ N ∧ P.length = N.toNat ∧ 0 ≤ σ.loc "i" ∧ σ.loc "i" ≤ N ∧
  ∀ j : Int, 0 ≤ j → j < σ.loc "i" → P[j.toNat]?.getD 0 = 1

/-- The loop over `p`: the cells struck so far are exactly the non-primes below `p²`. -/
def sieve_inv2 : Inv := fun σ₀ σ =>
  let N := σ.glob.vars "n"
  let P := σ.glob.arrs "isP"
  let p := σ.loc "p"
  N = σ₀.glob.vars "n" ∧ 2 ≤ N ∧ P.length = N.toNat ∧ 2 ≤ p ∧
  (∀ i : Int, 2 ≤ i → i < N → ¬ sieve_Struck p i → P[i.toNat]?.getD 0 = 1) ∧
  (∀ i : Int, 0 ≤ i → i < N → (i < 2 ∨ sieve_Struck p i) → P[i.toNat]?.getD 0 = 0)

/-- The striking loop: also the multiples of `p` in `[p², q)`. -/
def sieve_inv3 : Inv := fun σ₀ σ =>
  let N := σ.glob.vars "n"
  let P := σ.glob.arrs "isP"
  let p := σ.loc "p"
  let q := σ.loc "q"
  N = σ₀.glob.vars "n" ∧ 2 ≤ N ∧ P.length = N.toNat ∧ 2 ≤ p ∧ p * p ≤ q ∧ p ∣ q ∧
  (∀ i : Int, 2 ≤ i → i < N → ¬ sieve_Struck p i → ¬ (p ∣ i ∧ p * p ≤ i ∧ i < q) →
    P[i.toNat]?.getD 0 = 1) ∧
  (∀ i : Int, 0 ≤ i → i < N → (i < 2 ∨ sieve_Struck p i ∨ (p ∣ i ∧ p * p ≤ i ∧ i < q)) →
    P[i.toNat]?.getD 0 = 0)

def cert : LHL.Vcgen.Annots :=
  [(⟨"main"⟩, { spec := ⟨fun _ => True, fun _ _ => True⟩, invs := [sieve_inv1, sieve_inv2, sieve_inv3] })]

end LambdaHoare.Certs.Textbook.sieve
