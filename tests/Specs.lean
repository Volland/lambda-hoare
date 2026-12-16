import LHL.Examples.Programs

/-! Specifications λHoare adds for LHL example programs that LHL leaves unspecified.

`searchProg` (`LHL/Examples/Programs.lean:230`) has no spec in LHL.  `findSpec` and `searchSpec`
below were reviewed and accepted by the project owner on 2026-12-16 before any `searchProg` theorem
counted (M3 task 1.4). -/

namespace LambdaHoare.Specs

open LHL

/-- The contract of `find(x)` (`searchFind`, `LHL/Examples/Programs.lean:223`): called with one
    argument `x`, with `0 ≤ n` and `|a| = n`, it changes no global and returns `r`, either `-1`
    when `x` is not in `a`, or the first index of `x` in `a`: `0 ≤ r`, `a[r] = x`, and no
    `k < r` has `a[k] = x`. -/
def findSpec : Contract :=
  .returning
    (fun (γ, args) => ∃ x, args = [x] ∧ 0 ≤ γ.vars "n" ∧ (γ.arrs "a").length = (γ.vars "n").toNat)
    (fun (γ, args) r γ' => ∃ x, args = [x] ∧ γ' = γ ∧
      ((r = -1 ∧ x ∉ γ.arrs "a") ∨
       (0 ≤ r ∧ (γ.arrs "a")[r.toNat]? = some x ∧
         ∀ k : Nat, (k : Int) < r → (γ.arrs "a")[k]? ≠ some x)))

/-- `searchProg`'s `main`: with `0 ≤ n` and `|a| = n`, it sets `found` to `1` when `0` occurs in
    `a` and to `0` otherwise, and leaves `a` unchanged. -/
def searchSpec : Spec where
  pre := fun σ => 0 ≤ σ.glob.vars "n" ∧ (σ.glob.arrs "a").length = (σ.glob.vars "n").toNat
  post := fun σ₀ e =>
    e.state.glob.vars "found" = (if (0 : Int) ∈ σ₀.glob.arrs "a" then 1 else 0) ∧
      e.state.glob.arrs "a" = σ₀.glob.arrs "a"

end LambdaHoare.Specs
