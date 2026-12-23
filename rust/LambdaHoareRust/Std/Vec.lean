import LambdaHoareRust.Std.Model

/-!
Assumed contracts of `alloc::vec::Vec` (R4). A vector is `v_array` of its elements; capacity and
allocation failure are not modelled. Only functions that take the vector by value or by `&mut`:
an opaque call sees a `&` argument as a loan, not as the value behind it.
Hypotheses of the theorems that use them, never axioms: reviewed (`rust/docs/std.md`), shown
satisfiable, and checked against events recorded from the real `std`.
-/

namespace LambdaHoare.Rust.Std.Vec
open LambdaHoare.Rust.Llbc LambdaHoare.Rust.Std

-- @tg: implements:: [[openspec:rs-std-contracts#Assumed contract library]]
/-- `alloc::vec::Vec::<T>::new`: the empty vector. -/
def newF : Val → Option (Val × Val)
  | .v_nil => some (.v_array .v_nil, .v_nil)
  | _ => none
/-- The contract of `alloc::vec::Vec::<T>::new` (toolchain: `rust-toolchain.toml`; conformance:
`rust/tests/std-conformance/events/vec_new.json`). -/
def new : Contract := computes newF
theorem new_sat : ∀ a, new.pre a → ∃ r o, new.post a r o := computes_sat _
def new_checked : Checked new := computes_checked _
/-- The event checker of `new`, and what it decides. -/
def new.check : Val → Ret → Val → Bool := (new_checked).check
theorem new.check_iff (a : Val) (r : Ret) (o : Val) : new.check a r o = true ↔
    (new.pre a → new.post a r o) := (new_checked).check_iff a r o

/-- `alloc::vec::Vec::<T>::with_capacity`: the empty vector, for any capacity (a capacity the allocator refuses is not modelled). -/
def with_capacityF : Val → Option (Val × Val)
  | .v_cons (.v_int .usize _) .v_nil => some (.v_array .v_nil, .v_nil)
  | _ => none
/-- The contract of `alloc::vec::Vec::<T>::with_capacity` (toolchain: `rust-toolchain.toml`; conformance:
`rust/tests/std-conformance/events/vec_with_capacity.json`). -/
def with_capacity : Contract := computes with_capacityF
theorem with_capacity_sat : ∀ a, with_capacity.pre a → ∃ r o, with_capacity.post a r o := computes_sat _
def with_capacity_checked : Checked with_capacity := computes_checked _
/-- The event checker of `with_capacity`, and what it decides. -/
def with_capacity.check : Val → Ret → Val → Bool := (with_capacity_checked).check
theorem with_capacity.check_iff (a : Val) (r : Ret) (o : Val) : with_capacity.check a r o = true ↔
    (with_capacity.pre a → with_capacity.post a r o) := (with_capacity_checked).check_iff a r o

/-- `alloc::vec::Vec::<T>::push`: appends the element. -/
def pushF : Val → Option (Val × Val)
  | .v_cons (.v_mborrow _ (.v_array es)) (.v_cons x .v_nil) =>
      if isList es ∧ es.len + 1 < 2 ^ 63 then
        some (unit, vlist [.v_array (vlist (toList es ++ [x]))]) else none
  | _ => none
/-- The contract of `alloc::vec::Vec::<T>::push` (toolchain: `rust-toolchain.toml`; conformance:
`rust/tests/std-conformance/events/vec_push.json`). -/
def push : Contract := computes pushF
theorem push_sat : ∀ a, push.pre a → ∃ r o, push.post a r o := computes_sat _
def push_checked : Checked push := computes_checked _
/-- The event checker of `push`, and what it decides. -/
def push.check : Val → Ret → Val → Bool := (push_checked).check
theorem push.check_iff (a : Val) (r : Ret) (o : Val) : push.check a r o = true ↔
    (push.pre a → push.post a r o) := (push_checked).check_iff a r o

/-- `alloc::vec::Vec::<T>::pop`: removes and returns the last element, or `None` when the vector is empty. -/
def popF : Val → Option (Val × Val)
  | .v_cons (.v_mborrow _ (.v_array es)) .v_nil =>
      if isList es then
        match (toList es).getLast? with
        | none => some (none', vlist [.v_array .v_nil])
        | some x => some (some' x, vlist [.v_array (vlist (toList es).dropLast)])
      else none
  | _ => none
/-- The contract of `alloc::vec::Vec::<T>::pop` (toolchain: `rust-toolchain.toml`; conformance:
`rust/tests/std-conformance/events/vec_pop.json`). -/
def pop : Contract := computes popF
theorem pop_sat : ∀ a, pop.pre a → ∃ r o, pop.post a r o := computes_sat _
def pop_checked : Checked pop := computes_checked _
/-- The event checker of `pop`, and what it decides. -/
def pop.check : Val → Ret → Val → Bool := (pop_checked).check
theorem pop.check_iff (a : Val) (r : Ret) (o : Val) : pop.check a r o = true ↔
    (pop.pre a → pop.post a r o) := (pop_checked).check_iff a r o

/-- What `push` says about the vector: the old elements, then the new one, and the unit result. -/
theorem push_post {l : Num} {es x : Val} {r : Ret} {o : Val}
    (h : push.post (vlist [.v_mborrow l (.v_array es), x]) r o) (hl : isList es = true)
    (hn : es.len + 1 < 2 ^ 63) :
    r = .r_val unit ∧ ∃ es', o = vlist [.v_array es'] ∧ toList es' = toList es ++ [x] := by
  obtain ⟨h1, h2⟩ := h unit (vlist [.v_array (vlist (toList es ++ [x]))]) (by
    show (if _ then _ else _) = _; rw [if_pos ⟨hl, hn⟩])
  exact ⟨h1, _, h2, toList_vlist _⟩

end LambdaHoare.Rust.Std.Vec
