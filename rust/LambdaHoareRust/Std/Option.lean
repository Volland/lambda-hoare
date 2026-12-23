import LambdaHoareRust.Std.Model

/-!
Assumed contracts of `core::option::Option` (R4): `None` is variant 0, `Some` variant 1.
Hypotheses of the theorems that use them, never axioms: reviewed (`rust/docs/std.md`), shown
satisfiable, and checked against events recorded from the real `std`.
-/

namespace LambdaHoare.Rust.Std.Option
open LambdaHoare.Rust.Llbc LambdaHoare.Rust.Std

/-- `core::option::Option::<T>::unwrap`: the value inside; `None` is outside `pre` (it panics). -/
def unwrapF : Val → Option (Val × Val)
  | .v_cons (.v_adt (.s .z) (.v_cons v .v_nil)) .v_nil => some (v, .v_nil)
  | _ => none
/-- The contract of `core::option::Option::<T>::unwrap` (toolchain: `rust-toolchain.toml`; conformance:
`rust/tests/std-conformance/events/option_unwrap.json`). -/
def unwrap : Contract := computes unwrapF
theorem unwrap_sat : ∀ a, unwrap.pre a → ∃ r o, unwrap.post a r o := computes_sat _
def unwrap_checked : Checked unwrap := computes_checked _
/-- The event checker of `unwrap`, and what it decides. -/
def unwrap.check : Val → Ret → Val → Bool := (unwrap_checked).check
theorem unwrap.check_iff (a : Val) (r : Ret) (o : Val) : unwrap.check a r o = true ↔
    (unwrap.pre a → unwrap.post a r o) := (unwrap_checked).check_iff a r o

/-- `core::option::Option::<T>::unwrap_or`: the value inside, or the default. -/
def unwrap_orF : Val → Option (Val × Val)
  | .v_cons (.v_adt (.s .z) (.v_cons v .v_nil)) (.v_cons _ .v_nil) => some (v, .v_nil)
  | .v_cons (.v_adt .z .v_nil) (.v_cons d .v_nil) => some (d, .v_nil)
  | _ => none
/-- The contract of `core::option::Option::<T>::unwrap_or` (toolchain: `rust-toolchain.toml`; conformance:
`rust/tests/std-conformance/events/option_unwrap_or.json`). -/
def unwrap_or : Contract := computes unwrap_orF
theorem unwrap_or_sat : ∀ a, unwrap_or.pre a → ∃ r o, unwrap_or.post a r o := computes_sat _
def unwrap_or_checked : Checked unwrap_or := computes_checked _
/-- The event checker of `unwrap_or`, and what it decides. -/
def unwrap_or.check : Val → Ret → Val → Bool := (unwrap_or_checked).check
theorem unwrap_or.check_iff (a : Val) (r : Ret) (o : Val) : unwrap_or.check a r o = true ↔
    (unwrap_or.pre a → unwrap_or.post a r o) := (unwrap_or_checked).check_iff a r o

/-- `core::option::Option::<T>::ok_or`: `Ok` of the value inside, or `Err` of the given error. -/
def ok_orF : Val → Option (Val × Val)
  | .v_cons (.v_adt (.s .z) (.v_cons v .v_nil)) (.v_cons _ .v_nil) => some (ok v, .v_nil)
  | .v_cons (.v_adt .z .v_nil) (.v_cons e .v_nil) => some (err e, .v_nil)
  | _ => none
/-- The contract of `core::option::Option::<T>::ok_or` (toolchain: `rust-toolchain.toml`; conformance:
`rust/tests/std-conformance/events/option_ok_or.json`). -/
def ok_or : Contract := computes ok_orF
theorem ok_or_sat : ∀ a, ok_or.pre a → ∃ r o, ok_or.post a r o := computes_sat _
def ok_or_checked : Checked ok_or := computes_checked _
/-- The event checker of `ok_or`, and what it decides. -/
def ok_or.check : Val → Ret → Val → Bool := (ok_or_checked).check
theorem ok_or.check_iff (a : Val) (r : Ret) (o : Val) : ok_or.check a r o = true ↔
    (ok_or.pre a → ok_or.post a r o) := (ok_or_checked).check_iff a r o

-- @tg: implements:: [[openspec:rs-std-contracts#Contracts on shared references]]
/-- `core::option::Option::<T>::is_some`: whether the option behind `&self` is `Some`. -/
def is_someF : Val → Option (Val × Val)
  | .v_cons (.v_adt (.s .z) (.v_cons _ .v_nil)) .v_nil => some (.v_bool .k1, .v_nil)
  | .v_cons (.v_adt .z .v_nil) .v_nil => some (.v_bool .k0, .v_nil)
  | _ => none
/-- The contract of `core::option::Option::<T>::is_some` (toolchain: `rust-toolchain.toml`; conformance:
`rust/tests/std-conformance/events/option_is_some.json`). -/
def is_some : Contract := computes is_someF
theorem is_some_sat : ∀ a, is_some.pre a → ∃ r o, is_some.post a r o := computes_sat _
def is_some_checked : Checked is_some := computes_checked _
/-- The event checker of `is_some`, and what it decides. -/
def is_some.check : Val → Ret → Val → Bool := (is_some_checked).check
theorem is_some.check_iff (a : Val) (r : Ret) (o : Val) : is_some.check a r o = true ↔
    (is_some.pre a → is_some.post a r o) := (is_some_checked).check_iff a r o

/-- `core::option::Option::<T>::is_none`: whether the option behind `&self` is `None`. -/
def is_noneF : Val → Option (Val × Val)
  | .v_cons (.v_adt (.s .z) (.v_cons _ .v_nil)) .v_nil => some (.v_bool .k0, .v_nil)
  | .v_cons (.v_adt .z .v_nil) .v_nil => some (.v_bool .k1, .v_nil)
  | _ => none
/-- The contract of `core::option::Option::<T>::is_none` (toolchain: `rust-toolchain.toml`; conformance:
`rust/tests/std-conformance/events/option_is_none.json`). -/
def is_none : Contract := computes is_noneF
theorem is_none_sat : ∀ a, is_none.pre a → ∃ r o, is_none.post a r o := computes_sat _
def is_none_checked : Checked is_none := computes_checked _
/-- The event checker of `is_none`, and what it decides. -/
def is_none.check : Val → Ret → Val → Bool := (is_none_checked).check
theorem is_none.check_iff (a : Val) (r : Ret) (o : Val) : is_none.check a r o = true ↔
    (is_none.pre a → is_none.post a r o) := (is_none_checked).check_iff a r o

/-- `unwrap` may be called exactly on `Some v`, and returns `v`. -/
theorem unwrap_pre (a : Val) : unwrap.pre a ↔ ∃ v, a = vlist [some' v] := by
  constructor
  · intro h
    change (unwrapF a).isSome = true at h
    unfold unwrapF at h
    split at h
    · exact ⟨_, rfl⟩
    · simp at h
  · rintro ⟨v, rfl⟩; rfl
theorem unwrap_post {v : Val} {r : Ret} {o : Val} (h : unwrap.post (vlist [some' v]) r o) :
    r = .r_val v ∧ o = .v_nil := h v .v_nil rfl

end LambdaHoare.Rust.Std.Option
