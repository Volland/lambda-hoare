import LambdaHoareRust.Std.Model

/-!
Assumed contracts of `alloc::vec::Vec` (R4). A vector is `v_array` of its elements; capacity and
allocation failure are not modelled, except for the panic above `isize::MAX` bytes. A `&self` argument is
the vector itself: an opaque call shows its contract the value behind a `&`.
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

/-- The bytes an integer of type `t` takes. -/
def bytes (t : Ity) : Nat := t.width / 8

/-- `alloc::vec::Vec::<T>::with_capacity` for an integer type `t`: the empty vector, when the capacity
is at most `isize::MAX` bytes; it panics above (an allocation that fails is not modelled). -/
def with_capacityF (t : Ity) : Val → Option (Val × Val)
  | .v_cons (.v_int .usize n) .v_nil =>
      if n.toNat * bytes t < 2 ^ 63 then some (.v_array .v_nil, .v_nil) else none
  | _ => none
/-- The contract of `alloc::vec::Vec::<T>::with_capacity` (toolchain: `rust-toolchain.toml`; conformance:
`rust/tests/std-conformance/events/vec_with_capacity.json`). -/
def with_capacity (t : Ity) : Contract := computes (with_capacityF t)
theorem with_capacity_sat (t : Ity) : ∀ a, (with_capacity t).pre a → ∃ r o, (with_capacity t).post a r o := computes_sat _
def with_capacity_checked (t : Ity) : Checked (with_capacity t) := computes_checked _
/-- The event checker of `with_capacity`, and what it decides. -/
def with_capacity.check (t : Ity) : Val → Ret → Val → Bool := (with_capacity_checked t).check
theorem with_capacity.check_iff (t : Ity) (a : Val) (r : Ret) (o : Val) : with_capacity.check t a r o = true ↔
    ((with_capacity t).pre a → (with_capacity t).post a r o) := (with_capacity_checked t).check_iff a r o

/-- `alloc::vec::Vec::<T>::push` for an integer type `t`: appends the element. A full vector doubles its
capacity, and panics when that is over `isize::MAX` bytes, so `pre` leaves room for the doubling. -/
def pushF (t : Ity) : Val → Option (Val × Val)
  | .v_cons (.v_mborrow _ (.v_array es)) (.v_cons x .v_nil) =>
      if isList es ∧ (es.len + 1) * 2 * bytes t < 2 ^ 63 then
        some (unit, vlist [.v_array (vlist (toList es ++ [x]))]) else none
  | _ => none
/-- The contract of `alloc::vec::Vec::<T>::push` (toolchain: `rust-toolchain.toml`; conformance:
`rust/tests/std-conformance/events/vec_push.json`). -/
def push (t : Ity) : Contract := computes (pushF t)
theorem push_sat (t : Ity) : ∀ a, (push t).pre a → ∃ r o, (push t).post a r o := computes_sat _
def push_checked (t : Ity) : Checked (push t) := computes_checked _
/-- The event checker of `push`, and what it decides. -/
def push.check (t : Ity) : Val → Ret → Val → Bool := (push_checked t).check
theorem push.check_iff (t : Ity) (a : Val) (r : Ret) (o : Val) : push.check t a r o = true ↔
    ((push t).pre a → (push t).post a r o) := (push_checked t).check_iff a r o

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

-- @tg: implements:: [[openspec:rs-std-contracts#Contracts on shared references]]
/-- `alloc::vec::Vec::<T>::len`: the number of elements, of the vector behind `&self`. No vector has 2^64 elements or more. -/
def lenF : Val → Option (Val × Val)
  | .v_cons (.v_array es) .v_nil =>
      if isList es ∧ es.len < 2 ^ 64 then some (.v_int .usize (ofNat 64 es.len), .v_nil) else none
  | _ => none
/-- The contract of `alloc::vec::Vec::<T>::len` (toolchain: `rust-toolchain.toml`; conformance:
`rust/tests/std-conformance/events/vec_len.json`). -/
def len : Contract := computes lenF
theorem len_sat : ∀ a, len.pre a → ∃ r o, len.post a r o := computes_sat _
def len_checked : Checked len := computes_checked _
/-- The event checker of `len`, and what it decides. -/
def len.check : Val → Ret → Val → Bool := (len_checked).check
theorem len.check_iff (a : Val) (r : Ret) (o : Val) : len.check a r o = true ↔
    (len.pre a → len.post a r o) := (len_checked).check_iff a r o

/-- `alloc::vec::Vec::<T>::is_empty`: whether the vector behind `&self` has no element. -/
def is_emptyF : Val → Option (Val × Val)
  | .v_cons (.v_array .v_nil) .v_nil => some (.v_bool .k1, .v_nil)
  | .v_cons (.v_array (.v_cons _ _)) .v_nil => some (.v_bool .k0, .v_nil)
  | _ => none
/-- The contract of `alloc::vec::Vec::<T>::is_empty` (toolchain: `rust-toolchain.toml`; conformance:
`rust/tests/std-conformance/events/vec_is_empty.json`). -/
def is_empty : Contract := computes is_emptyF
theorem is_empty_sat : ∀ a, is_empty.pre a → ∃ r o, is_empty.post a r o := computes_sat _
def is_empty_checked : Checked is_empty := computes_checked _
/-- The event checker of `is_empty`, and what it decides. -/
def is_empty.check : Val → Ret → Val → Bool := (is_empty_checked).check
theorem is_empty.check_iff (a : Val) (r : Ret) (o : Val) : is_empty.check a r o = true ↔
    (is_empty.pre a → is_empty.post a r o) := (is_empty_checked).check_iff a r o

/-- What `push` says about the vector: the old elements, then the new one, and the unit result. -/
theorem push_post {t : Ity} {l : Num} {es x : Val} {r : Ret} {o : Val}
    (h : (push t).post (vlist [.v_mborrow l (.v_array es), x]) r o) (hl : isList es = true)
    (hn : (es.len + 1) * 2 * bytes t < 2 ^ 63) :
    r = .r_val unit ∧ ∃ es', o = vlist [.v_array es'] ∧ toList es' = toList es ++ [x] := by
  obtain ⟨h1, h2⟩ := h unit (vlist [.v_array (vlist (toList es ++ [x]))]) (by
    show (if _ then _ else _) = _; rw [if_pos ⟨hl, hn⟩])
  exact ⟨h1, _, h2, toList_vlist _⟩

end LambdaHoare.Rust.Std.Vec
