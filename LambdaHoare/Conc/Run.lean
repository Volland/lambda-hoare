import LambdaHoare.Conc.Refute

/-!
# `#lh_conc_run`

`#lh_conc_run P (globals := [("x", 0)]) (arrays := …) (havoc := […]) (schedule := ["l", "r"]) (fuel := n)`
runs `main` of the concurrent program `P` in the ELPI interleaving mirror (`elpi/lh_conc.elpi`)
from the entry state with those globals and arrays and every local `0`. When more than one
thread can step, the next `schedule` entry (a thread path: `"l"`, `"r"`, `"rl"`, …, with an
optional count: `"r12"` is twelve such steps) picks the step; with the schedule used up, the leftmost thread steps. `havoc` steps take the given values
in order. It prints one line per step (thread path and `CStep` constructor), then the outcome
and the final state. Untrusted: it proves nothing; `lh_conc_refute` replays runs in the kernel.
-/

namespace LambdaHoare.Conc

open Lean Elab Command

syntax lhConcRunOpt := " (" ident " := " term ")"
syntax (name := lhConcRun) "#lh_conc_run " ident lhConcRunOpt* : command

-- @tg: implements:: [[openspec:lh-conc#Interleaving step mirror]]
@[command_elab lhConcRun] def elabLhConcRun : CommandElab := fun stx => do
  let p := stx[1]
  let mut opts : Std.HashMap String String := {}
  let mut fuel := 1000
  for o in stx[2].getArgs do
    let key := o[1].getId.toString
    unless ["globals", "arrays", "havoc", "schedule", "fuel"].contains key do
      throwErrorAt o[1] "lh_conc_run: unknown option {key} (expected globals, arrays, havoc, schedule or fuel)"
    if opts.contains key then throwErrorAt o[1] "lh_conc_run: option {key} given twice"
    let v := toString (← liftCoreM (PrettyPrinter.ppTerm ⟨o[3]⟩))
    if key == "fuel" then
      match o[3].isNatLit? with
      | some n => fuel := n
      | none => throwErrorAt o[3] "lh_conc_run: fuel must be a numeral"
    opts := opts.insert key v
  let get k := (opts.get? k).getD "[]"
  let q := s!"lh.conc.run \{\{{p.getId}}} \{\{(({get "globals"}) : List (String × Int))}} " ++
    s!"\{\{(({get "arrays"}) : List (String × List Int))}} \{\{(({get "havoc"}) : List Int)}} " ++
    s!"\{\{(({get "schedule"}) : List String)}} {fuel} Out"
  let out ← liftTermElabM do
    let sols ← Elpi.query lh_conc q LambdaHoare.Conc.Common.searchSteps
    match sols.head? with
    | some (.ok sol) =>
      match (sol.get? "Out" : Option String) with
      | some s => pure s
      | none => throwError "lh_conc_run: no output"
    | some (.error e) => throwError "lh_conc_run: {e}"
    | none => throwError "lh_conc_run: no clause applies (the mirror has no step for this configuration)"
  logInfoAt p m!"{out}"

end LambdaHoare.Conc
