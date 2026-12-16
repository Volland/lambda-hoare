import LambdaHoare

/-! Reflection of the 12 example programs, and the error on an unreadable subterm. -/

open Elpi.Cmd

-- @tg: verifies:: [[openspec:lh-exec#Reflection of Lean programs#All example programs reflect]]
lh_reflect_roundtrip LHL.Examples.arrayMax "exec.rt.arrayMax"
lh_reflect_roundtrip LHL.Examples.arrayMaxBuggy "exec.rt.arrayMaxBuggy"
lh_reflect_roundtrip LHL.Examples.svSafe "exec.rt.svSafe"
lh_reflect_roundtrip LHL.Examples.svBug "exec.rt.svBug"
lh_reflect_roundtrip LHL.Examples.factProg "exec.rt.factProg"
lh_reflect_roundtrip LHL.Examples.clampProg "exec.rt.clampProg"
lh_reflect_roundtrip LHL.Examples.bytesProg "exec.rt.bytesProg"
lh_reflect_roundtrip LHL.Examples.counterProg "exec.rt.counterProg"
lh_reflect_roundtrip LHL.Examples.searchProg "exec.rt.searchProg"
lh_reflect_roundtrip LHL.Examples.divProg "exec.rt.divProg"
lh_reflect_roundtrip LHL.Examples.noValProg "exec.rt.noValProg"
lh_reflect_roundtrip LHL.Examples.vacuousProg "exec.rt.vacuousProg"

#guard exec.rt.arrayMax == LHL.Examples.arrayMax
#guard exec.rt.arrayMaxBuggy == LHL.Examples.arrayMaxBuggy
#guard exec.rt.svSafe == LHL.Examples.svSafe
#guard exec.rt.svBug == LHL.Examples.svBug
#guard exec.rt.factProg == LHL.Examples.factProg
#guard exec.rt.clampProg == LHL.Examples.clampProg
#guard exec.rt.bytesProg == LHL.Examples.bytesProg
#guard exec.rt.counterProg == LHL.Examples.counterProg
#guard exec.rt.searchProg == LHL.Examples.searchProg
#guard exec.rt.divProg == LHL.Examples.divProg
#guard exec.rt.noValProg == LHL.Examples.noValProg
#guard exec.rt.vacuousProg == LHL.Examples.vacuousProg

-- @tg: verifies:: [[openspec:lh-exec#Reflection of Lean programs#Opaque subterm is reported]]
/-- error: tactic lh_reflect_cmd failed: lh_reflect: cannot read c : LHL.Cmd (not a constructor after whnf) -/
#guard_msgs in
example (c : LHL.Cmd) : True := by elpi lh_reflect_cmd (LHL.Cmd.seq LHL.Cmd.skip c)
