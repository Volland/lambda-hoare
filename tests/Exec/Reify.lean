import LambdaHoare

/-! Reification of mirror derivations into `LHL.BigStep` terms, checked by the kernel. -/

open Elpi.Cmd

-- @tg: verifies:: [[openspec:lh-exec#Mirror derivations reify to BigStep terms#svBug's run reifies]]
#lh_reify exec.svBug_run LHL.Examples.svBug (havoc := [99]) (fuel := 10)

/--
info: exec.svBug_run :
  LHL.BigStep LHL.Examples.svBug.table
    (match LHL.findProc LHL.Examples.svBug.procs LHL.Examples.svBug.main with
    | some q => q.body
    | none => LHL.Cmd.skip)
    (LHL.Interp.mkEntry LHL.Examples.svBug (LHL.Interp.vals []) (LHL.Interp.arrs []))
    (Except.error LHL.Fault.assertionFailed)
-/
#guard_msgs in
#check exec.svBug_run

#lh_reify exec.search_run LHL.Examples.searchProg (globals := [("n", 3)]) (arrays := [("a", [5, 0, 7])]) (fuel := 20)

-- A wrong clause, loaded only here: it records `ite_true` where `run` takes the false branch.
-- Lean rejects the reified term and the error names the constructor and the program.
-- @tg: verifies:: [[openspec:lh-exec#Mirror derivations reify to BigStep terms#The kernel wins over a wrong derivation]]
/--
error: lh_reify: BigStep.seq_ok rejected for LHL.Examples.searchProg: Application type mismatch
-/
#guard_msgs (error, substring := true) in
#elpi lh_exec lp%{
  (pi N\ pi F\ pi C1\ pi C2\ pi S\ pi H\ pi O\ pi D\
     lh.step.ite (r.ok ff) N F C1 C2 S H O (d.ite_true D) :- !, lh.run N F C2 S H O D) =>
  lh.cmd.reify {{LHL.Examples.searchProg}} {{([("n", 3)] : List (String × Int))}}
    {{([("a", [5, 1, 7])] : List (String × List Int))}} {{([] : List Int)}} 20 "LHL.Examples.searchProg"
    "LHL.BigStep (LHL.Program.table LHL.Examples.searchProg) (match LHL.findProc LHL.Examples.searchProg.procs LHL.Examples.searchProg.main with | some q => q.body | none => LHL.Cmd.skip) (LHL.Interp.mkEntry LHL.Examples.searchProg (LHL.Interp.vals [(LHL.GVar.mk \"n\", 3)]) (LHL.Interp.arrs [(LHL.GAVar.mk \"a\", [5, 1, 7])])) _"
    Prf Out }%
