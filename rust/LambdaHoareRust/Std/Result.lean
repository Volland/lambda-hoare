import LambdaHoareRust.Std.Model

/-!
Assumed contracts of `core::result::Result` (R4): `Ok` is variant 0, `Err` variant 1.
Hypotheses of the theorems that use them, never axioms: reviewed (`rust/docs/std.md`), shown
satisfiable, and checked against events recorded from the real `std`.
-/

namespace LambdaHoare.Rust.Std.Result
open LambdaHoare.Rust.Llbc LambdaHoare.Rust.Std

/-- `core::result::Result::<T, E>::unwrap`: the value inside; `Err` is outside `pre` (it panics). -/
def unwrapF : Val → Option (Val × Val)
  | .v_cons (.v_adt .z (.v_cons v .v_nil)) .v_nil => some (v, .v_nil)
  | _ => none
/-- The contract of `core::result::Result::<T, E>::unwrap` (toolchain: `rust-toolchain.toml`; conformance:
`rust/tests/std-conformance/events/result_unwrap.json`). -/
def unwrap : Contract := computes unwrapF
theorem unwrap_sat : ∀ a, unwrap.pre a → ∃ r o, unwrap.post a r o := computes_sat _
def unwrap_checked : Checked unwrap := computes_checked _
/-- The event checker of `unwrap`, and what it decides. -/
def unwrap.check : Val → Ret → Val → Bool := (unwrap_checked).check
theorem unwrap.check_iff (a : Val) (r : Ret) (o : Val) : unwrap.check a r o = true ↔
    (unwrap.pre a → unwrap.post a r o) := (unwrap_checked).check_iff a r o

/-- `core::result::Result::<T, E>::unwrap_or`: the value inside, or the default. -/
def unwrap_orF : Val → Option (Val × Val)
  | .v_cons (.v_adt .z (.v_cons v .v_nil)) (.v_cons _ .v_nil) => some (v, .v_nil)
  | .v_cons (.v_adt (.s .z) (.v_cons _ .v_nil)) (.v_cons d .v_nil) => some (d, .v_nil)
  | _ => none
/-- The contract of `core::result::Result::<T, E>::unwrap_or` (toolchain: `rust-toolchain.toml`; conformance:
`rust/tests/std-conformance/events/result_unwrap_or.json`). -/
def unwrap_or : Contract := computes unwrap_orF
theorem unwrap_or_sat : ∀ a, unwrap_or.pre a → ∃ r o, unwrap_or.post a r o := computes_sat _
def unwrap_or_checked : Checked unwrap_or := computes_checked _
/-- The event checker of `unwrap_or`, and what it decides. -/
def unwrap_or.check : Val → Ret → Val → Bool := (unwrap_or_checked).check
theorem unwrap_or.check_iff (a : Val) (r : Ret) (o : Val) : unwrap_or.check a r o = true ↔
    (unwrap_or.pre a → unwrap_or.post a r o) := (unwrap_or_checked).check_iff a r o

end LambdaHoare.Rust.Std.Result
