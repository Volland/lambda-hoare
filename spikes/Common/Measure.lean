import Lean

/-!
`#measure "name" in <command>` elaborates the command (kernel check included) and prints one
JSON line `{"name": …, "wall_ms": …, "heartbeats": …, "ok": …}`; `scripts/spike-result.py`
collects these lines. Errors of the command are kept as messages, so a failing variant is
recorded, not hidden.
-/

open Lean Elab Command

/-- `#measure_fail` is `#measure` for a variant that must fail (out of fuel): its errors are
checked to exist and then dropped, and the JSON line says `"ok": false`. -/
syntax "#measure_fail " str " in " command : command

def measureCore (name : String) (cmd : Syntax) (expectFail : Bool) : CommandElabM Unit := do
  let t0 ← IO.monoMsNow
  let h0 ← IO.getNumHeartbeats
  let before := (← get).messages.toList.length
  let saved := (← get).messages
  elabCommand cmd
  let h1 ← IO.getNumHeartbeats
  let t1 ← IO.monoMsNow
  let msgs := (← get).messages.toList.drop before
  let ok := !msgs.any (·.severity == .error)
  if expectFail then
    unless !ok do throwError "#measure_fail: {name} was expected to fail but succeeded"
    modify fun st => { st with messages := saved }
  let j := Json.mkObj [("name", name), ("wall_ms", toJson (t1 - t0)),
    ("heartbeats", toJson ((h1 - h0) / 1000)), ("ok", toJson ok)]
  -- heartbeats are reported in the unit of `maxHeartbeats` (thousands)
  logInfo m!"MEASURE {j.compress}"

elab "#measure " name:str " in " cmd:command : command => measureCore name.getString cmd false

elab_rules : command
  | `(#measure_fail $name:str in $cmd:command) => measureCore name.getString cmd true
