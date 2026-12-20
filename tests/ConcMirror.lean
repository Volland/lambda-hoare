import LambdaHoare
import LHLConc.Examples.RacyCounter

/-! The interleaving mirror (`elpi/lh_conc.elpi`): coverage of `CStep` and a scheduled run. -/

-- @tg: verifies:: [[openspec:lh-conc#Interleaving step mirror#Mirror coverage]]
/-- info: CStep 44/44 -/
#guard_msgs in
#eval show IO Unit from do
  let out ← IO.Process.output { cmd := "python3", args := #["-I", "scripts/check-mirror.py", "--conc"] }
  IO.println out.stdout.trimAscii.toString
  unless out.exitCode == 0 do throw <| IO.userError out.stderr

-- The six constructors the scenario names each have their clause, headed with their line.
/--
info: CStep.parLeft — Semantics.lean:L281
CStep.parRight — Semantics.lean:L284
CStep.parDone — Semantics.lean:L290
CStep.atomic — Semantics.lean:L252
CStep.await — Semantics.lean:L256
CStep.frameRet — Semantics.lean:L279
-/
#guard_msgs in
#eval show IO Unit from do
  let src ← IO.FS.readFile "elpi/lh_conc.elpi"
  for c in ["parLeft", "parRight", "parDone", "atomic", "await", "frameRet"] do
    match (src.splitOn "\n").find? (fun l => l.startsWith s!"% CStep.{c} — ") with
    | some l => IO.println (l.drop 2)
    | none => IO.println s!"CStep.{c}: no clause"

-- @tg: verifies:: [[openspec:lh-conc#Interleaving step mirror#Fork and join of RacyCounter]]
/--
info: 1. [] par
2. [l] (parLeft seq)
3. [l] (parLeft (seqStep (lassign_ok (v := 0) rfl)))
4. [l] (parLeft seqDone)
5. [l] (parLeft (gassign_ok (v := 1) rfl))
6. [r] (parRight seq)
7. [r] (parRight (seqStep (lassign_ok (v := 1) rfl)))
8. [r] (parRight seqDone)
9. [r] (parRight (gassign_ok (v := 2) rfl))
10. [] (parDone rfl rfl)   (par locals: left t = 0; right t = 1)
done
state: x = 2; locals: t = 0
-/
#guard_msgs in
#lh_conc_run LHL.Conc.Examples.RacyCounter.program (globals := [("x", 0)])
