import LambdaHoareRust.Std.Report

/-! The event checker: a kept event of the real `Vec::pop` passes the library's contract and refutes a
wrong draft. The full recordings are checked by `scripts/run-std-conformance.py`. -/

namespace LambdaHoare.Rust.Std
open LambdaHoare.Rust.Llbc

/-- info: std conformance: Std.Vec.pop: 1 events pass, 1 of them inside pre (tested, not proved complete) -/
#guard_msgs in #lh_rs_check_events Vec.pop "tests/std-conformance/events/regressions/vec_pop_empty.json"

-- @tg: verifies:: [[openspec:rs-std-contracts#Conformance against real std#Real std wins over a wrong contract]]
/-- A wrong draft of `Vec::pop`: it always returns `Some _`. -/
def Vec.popDraftF : Val → Option (Val × Val)
  | .v_cons (.v_mborrow _ (.v_array es)) .v_nil =>
      some (some' ((toList es).getLast?.getD .v_nil), vlist [.v_array (vlist (toList es).dropLast)])
  | _ => none
def Vec.pop_draft : Contract := computes popDraftF
def Vec.pop_draft.check : Val → Ret → Val → Bool := (computes_checked popDraftF).check
/-- error: std conformance: Std.Vec.pop_draft fails on event #0 {"args":[{"mut":{"vec":[]}}],"outs":[{"vec":[]}],"ret":{"adt":[0,[]]}} (1 of 1 fail) — the real std wins; fix the contract -/
#guard_msgs in #lh_rs_check_events Vec.pop_draft "tests/std-conformance/events/regressions/vec_pop_empty.json"

/-- info: std conformance: Std.Vec.len: 1 events pass, 1 of them inside pre (tested, not proved complete) -/
#guard_msgs in #lh_rs_check_events Vec.len "tests/std-conformance/events/regressions/vec_len_two.json"
/-- The same call with the length changed by one, either way, does not pass. -/
example : Vec.len.check (vlist [.v_array (vlist [int .u32 7, int .u32 9])]) (.r_val (int .usize 2)) .v_nil = true ∧
    Vec.len.check (vlist [.v_array (vlist [int .u32 7, int .u32 9])]) (.r_val (int .usize 3)) .v_nil = false ∧
    Vec.len.check (vlist [.v_array (vlist [int .u32 7, int .u32 9])]) (.r_val (int .usize 1)) .v_nil = false := by
  decide +kernel

/-- info: std conformance: Std.Vec.with_capacity: 2 events pass, 1 of them inside pre (tested, not proved complete) -/
#guard_msgs in #lh_rs_check_events (Vec.with_capacity .u32) "tests/std-conformance/events/regressions/vec_with_capacity_overflow.json"

/-- The library's first `with_capacity`, which allowed every capacity: the real one panics above
`isize::MAX` bytes. Found in review, since the first recordings had small capacities only. -/
def Vec.with_capacity_draftF : Val → Option (Val × Val)
  | .v_cons (.v_int .usize _) .v_nil => some (.v_array .v_nil, .v_nil)
  | _ => none
def Vec.with_capacity_draft : Contract := computes with_capacity_draftF
def Vec.with_capacity_draft.check : Val → Ret → Val → Bool := (computes_checked with_capacity_draftF).check
/-- error: std conformance: Std.Vec.with_capacity_draft fails on event #1 {"args":[{"usize":"18446744073709551615"}],"outs":[],"ret":"panic"} (1 of 2 fail) — the real std wins; fix the contract -/
#guard_msgs in #lh_rs_check_events Vec.with_capacity_draft "tests/std-conformance/events/regressions/vec_with_capacity_overflow.json"

/-- A contract whose `pre` admits no recorded call has not been tested. -/
def Vec.pop_none : Contract := computes fun _ => none
def Vec.pop_none.check : Val → Ret → Val → Bool := (computes_checked fun _ => none).check
/-- error: std conformance: Std.Vec.pop_none: no event is inside pre, so nothing was tested -/
#guard_msgs in #lh_rs_check_events Vec.pop_none "tests/std-conformance/events/regressions/vec_pop_empty.json"

end LambdaHoare.Rust.Std
