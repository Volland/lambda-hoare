import LambdaHoareRust.Std.Int

/-!
Assumed contracts of `core::cmp::min` and `max` at integer types (R4).
Hypotheses of the theorems that use them, never axioms: reviewed (`rust/docs/std.md`), shown
satisfiable, and checked against events recorded from the real `std`.
-/

namespace LambdaHoare.Rust.Std.Cmp
open LambdaHoare.Rust.Llbc LambdaHoare.Rust.Std

/-- The contract of `core::cmp::min::<t>` at an integer type (conformance: `events/min.json`). -/
def min (t : Ity) : Contract := computes (int2 t fun x y => int t (Min.min x y))
theorem min_sat (t : Ity) : ∀ a, (min t).pre a → ∃ r o, (min t).post a r o := computes_sat _
def min_checked (t : Ity) : Checked (min t) := computes_checked _
/-- The event checker of `min`, and what it decides. -/
def min.check (t : Ity) : Val → Ret → Val → Bool := (min_checked t).check
theorem min.check_iff (t : Ity) (a : Val) (r : Ret) (o : Val) : min.check t a r o = true ↔
    ((min t).pre a → (min t).post a r o) := (min_checked t).check_iff a r o
/-- The contract of `core::cmp::max::<t>` at an integer type (conformance: `events/max.json`). -/
def max (t : Ity) : Contract := computes (int2 t fun x y => int t (Max.max x y))
theorem max_sat (t : Ity) : ∀ a, (max t).pre a → ∃ r o, (max t).post a r o := computes_sat _
def max_checked (t : Ity) : Checked (max t) := computes_checked _
/-- The event checker of `max`, and what it decides. -/
def max.check (t : Ity) : Val → Ret → Val → Bool := (max_checked t).check
theorem max.check_iff (t : Ity) (a : Val) (r : Ret) (o : Val) : max.check t a r o = true ↔
    ((max t).pre a → (max t).post a r o) := (max_checked t).check_iff a r o

end LambdaHoare.Rust.Std.Cmp
