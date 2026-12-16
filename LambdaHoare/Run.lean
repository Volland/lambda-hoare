import LambdaHoare.Exec

/-!
# `#lh_run`

`#lh_run P (globals := [("n", 1)]) (arrays := [("a", [-1])]) (havoc := [50]) (fuel := 100)`
runs program `P` in the ELPI mirror from the entry state `LHL.Interp.mkEntry` would build, and
prints the outcome, the unused oracle and the final values of the declared globals, arrays and
`main`'s locals, in declaration order. Untrusted: it proves nothing (M2 replays runs in the
kernel).
-/

namespace LambdaHoare

open Lean Elab Command

/-- One option of `#lh_run`: `(globals := …)`, `(arrays := …)`, `(havoc := …)` or `(fuel := n)`. -/
syntax lhRunOpt := " (" ident " := " term ")"
syntax (name := lhRun) "#lh_run " ident lhRunOpt* : command

/-- The ELPI step budget of one `#lh_run` (resolution steps, not LHL fuel). -/
def runSteps : Nat := 200000000

-- @tg: implements:: [[openspec:lh-exec#Run command]]
@[command_elab lhRun] def elabLhRun : CommandElab := fun stx => do
  let p := stx[1]
  let mut opts : Std.HashMap String String := {}
  let mut fuel := 1000
  for o in stx[2].getArgs do
    let key := o[1].getId.toString
    unless ["globals", "arrays", "havoc", "fuel"].contains key do
      throwErrorAt o[1] "lh_run: unknown option {key} (expected globals, arrays, havoc or fuel)"
    if opts.contains key then throwErrorAt o[1] "lh_run: option {key} given twice"
    let v := toString (← liftCoreM (PrettyPrinter.ppTerm ⟨o[3]⟩))
    if key == "fuel" then
      match o[3].isNatLit? with
      | some n => fuel := n
      | none => throwErrorAt o[3] "lh_run: fuel must be a numeral"
    opts := opts.insert key v
  let get k := (opts.get? k).getD "[]"
  let q := s!"lh.cmd.run \{\{{p.getId}}} \{\{(({get "globals"}) : List (String × Int))}} " ++
    s!"\{\{(({get "arrays"}) : List (String × List Int))}} \{\{(({get "havoc"}) : List Int)}} {fuel} Out"
  let out ← liftTermElabM do
    let sols ← Elpi.query lh_exec q runSteps
    match sols.head? with
    | some (.ok sol) =>
      match (sol.get? "Out" : Option String) with
      | some s => pure s
      | none => throwError "lh_run: no output"
    | some (.error e) => throwError "lh_run: {e}"
    | none => throwError "lh_run: no clause applies (the mirror has no answer for this run)"
  logInfoAt p m!"{out}"

end LambdaHoare
