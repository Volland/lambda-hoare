import LambdaHoare

/-!
# Differential harness

`#lh_diff cases` runs every `Case` of the list constant `cases` twice: in the ELPI mirror
(`lh.run`, counting solutions with `std.findall`) and with LHL's reference interpreter
(`LHL.Interp.runMain` from `LHL.Interp.mkEntry`), prints both in the `#lh_run` format and
compares them. A case agrees when the texts are equal; a program agrees when all its cases do.
It reports `differential: a/b agree` (programs) and `deterministic: c/d` (runs with exactly one
solution), fails naming every disagreeing case with both outcomes, and records the counts as
`LambdaHoare.Test.Results.<cases>` for `#lh_diff_total`. `#lh_ediff` does the same for
expressions against `LHL.evalExpr`.
-/

namespace LambdaHoare.Test

open Lean Elab Command LHL LHL.Interp

/-- One differential run: a program, its inputs, the havoc oracle and the fuel. -/
structure Case where
  name : String
  prog : Program
  globals : List (String × Int) := []
  arrays : List (String × List Int) := []
  havoc : List Int := []
  fuel : Nat := 1000

/-- One expression in a state given by its globals, locals and arrays. -/
structure ECase where
  e : LHL.Expr
  globals : List (String × Int) := []
  locals : List (String × Int) := []
  arrays : List (String × List Int) := []

def showInts (l : List Int) : String := "[" ++ ", ".intercalate (l.map toString) ++ "]"

def showFault : Fault → String
  | .divisionByZero => "divisionByZero"
  | .moduloByZero => "moduloByZero"
  | .readOutOfBounds => "readOutOfBounds"
  | .writeOutOfBounds => "writeOutOfBounds"
  | .assertionFailed => "assertionFailed"
  | .noReturnValue => "noReturnValue"
  | .undefinedProcedure => "undefinedProcedure"

def showExit : Exit → String
  | .ok _ => "done ok"
  | .ret none _ => "done ret"
  | .ret (some v) _ => s!"done ret {v}"

def showState (prog : Program) (σ : LHL.State) : List String :=
  prog.ints.map (fun g => s!"{g.name} = {σ.glob.vars g}") ++
  prog.arrays.map (fun (a, _) => s!"{a.name} = {showInts (σ.glob.arrs a)}") ++
  match findProc prog.procs prog.main with
  | some p => (p.params ++ p.locals).map (fun x => s!"{x.name} = {σ.loc x}")
  | none => []

/-- The reference side: LHL's interpreter, printed as `#lh_run` prints. -/
def Case.ref (c : Case) : String :=
  let σ := mkEntry c.prog (vals (c.globals.map fun (n, v) => (⟨n⟩, v)))
    (arrs (c.arrays.map fun (n, v) => (⟨n⟩, v)))
  match runMain c.prog c.fuel σ c.havoc with
  | .outOfFuel => s!"out_of_fuel after fuel {c.fuel}"
  | .blocked => "blocked"
  | .done (.error k, hs) => s!"done error {showFault k}\noracle left: {showInts hs}"
  | .done (.ok e, hs) =>
    "\n".intercalate ([showExit e, s!"oracle left: {showInts hs}"] ++ showState c.prog e.state)

def ECase.ref (c : ECase) : String :=
  let σ : LHL.State :=
    { glob := { vars := (fun g => (c.globals.lookup g.name).getD 0),
                arrs := (fun a => (c.arrays.lookup a.name).getD []) },
      loc := (fun x => (c.locals.lookup x.name).getD 0) }
  match evalExpr c.e σ with
  | .ok v => s!"ok {v}"
  | .error k => s!"error {showFault k}"

def Case.describe (c : Case) : String :=
  s!"{c.name} (globals := {c.globals}) (arrays := {c.arrays}) (havoc := {c.havoc}) (fuel := {c.fuel})"

-- The ELPI program of the tests: `lh_exec`'s files and the batch predicates.
elpi_program lh_test
elpi_accumulate lh_test lp%{ accumulate lean. }%
elpi_accumulate lh_test file "../../elpi/lh_ast.elpi"
elpi_accumulate lh_test file "../../elpi/lh_reflect.elpi"
elpi_accumulate lh_test file "../../elpi/lh_eval.elpi"
elpi_accumulate lh_test file "../../elpi/lh_bigstep.elpi"
elpi_accumulate lh_test file "../../elpi/lh_show.elpi"
elpi_accumulate lh_test file "../../elpi/lh_reify.elpi"
elpi_accumulate lh_test file "../../elpi/lh_diff.elpi"

def querySteps : Nat := 2000000000

/-- Run an ELPI batch predicate on constant `n` and read its list of strings. -/
def elpiBatch (pred : String) (n : Name) : TermElabM (List String) := do
  let sols ← Elpi.query lh_test s!"{pred} \{\{{n}}} Outs" querySteps
  match sols.head? with
  | some (.ok sol) =>
    match (sol.get? "Outs" : Option (List String)) with
    | some l => pure l
    | none => throwError "lh_diff: the batch returned no list"
  | some (.error e) => throwError "lh_diff: {e}"
  | none => throwError "lh_diff: no clause applies to the batch"

unsafe def evalStrings (t : Term) : TermElabM (List String) := do
  let e ← Term.elabTermEnsuringType t (some (mkApp (mkConst ``List [0]) (mkConst ``String)))
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  Meta.evalExpr (List String) (mkApp (mkConst ``List [0]) (mkConst ``String)) e

private def split1 (s : String) : Nat × String :=
  match s.splitOn "\n" with
  | c :: rest => (c.toNat!, "\n".intercalate rest)
  | [] => (0, "")

/-- Solution count, printed derivation and printed outcome of one mirror run. -/
private def split2 (s : String) : Nat × String × String :=
  match s.splitOn "\n" with
  | c :: d :: rest => (c.toNat!, d, "\n".intercalate rest)
  | _ => (0, "", "")

/-- The `BigStep` constructors (`d.<ctor>`) named in a printed derivation. -/
def derivCtors (d : String) : List String :=
  ((d.splitOn "d.").drop 1).map fun t => (t.takeWhile fun c => c.isAlphanum || c == '_').toString

/-- The 39 constructors of `LHL.BigStep`, read from the environment. -/
def bigStepCtors : CoreM (List String) := do
  let some (.inductInfo iv) := (← getEnv).find? ``LHL.BigStep | throwError "no LHL.BigStep"
  pure (iv.ctors.map fun n => n.getString!)

/-- Record `(agree, programs, deterministic, runs)` as `LambdaHoare.Test.Results.<n>`. -/
def record (n : Name) (a b c d : Nat) : CommandElabM Unit := do
  let decl := mkIdent (`_root_ ++ `LambdaHoare.Test.Results ++ n)
  elabCommand (← `(def $decl : Nat × Nat × Nat × Nat := ($(quote a), $(quote b), $(quote c), $(quote d))))

syntax (name := lhDiff) "#lh_diff " ident : command
syntax (name := lhEDiff) "#lh_ediff " ident : command
syntax (name := lhDiffTotal) "#lh_diff_total" : command

-- @tg: implements:: [[openspec:lh-exec#Differential agreement with LHL Interp]]
-- @tg: implements:: [[openspec:lh-exec#Oracle-mode runs are deterministic]]
@[command_elab lhDiff] unsafe def elabLhDiff : CommandElab := fun stx => do
  let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo stx[1])
  let (mine, refs, descs, names) ← liftTermElabM do
    let mine ← elpiBatch "lh.cmd.diffs" n
    let refs ← evalStrings (← `(($(mkIdent n) : List LambdaHoare.Test.Case).map Case.ref))
    let descs ← evalStrings (← `(($(mkIdent n) : List LambdaHoare.Test.Case).map Case.describe))
    let names ← evalStrings (← `(($(mkIdent n) : List LambdaHoare.Test.Case).map Case.name))
    pure (mine, refs, descs, names)
  let mut bad : Std.HashSet String := {}
  let mut det : Nat := 0
  let mut seen : Std.HashSet String := {}
  for m in mine, r in refs, d in descs, nm in names do
    let (cnt, deriv, out) := split2 m
    for c in derivCtors deriv do seen := seen.insert c
    if cnt == 1 then det := det + 1
    else logError m!"lh_diff: {cnt} solutions (expected 1) for {d}"
    if out != r then
      bad := bad.insert nm
      logError m!"lh_diff: disagreement on {d}\n-- mirror --\n{out}\n-- LHL.Interp.run --\n{r}"
  let progs := names.eraseDups
  let agree := progs.length - bad.size
  let all ← liftCoreM bigStepCtors
  let missing := all.filter (!seen.contains ·)
  let cov := s!"BigStep coverage: {all.length - missing.length}/{all.length}" ++
    (if missing.isEmpty then "" else s!" (missing: {", ".intercalate missing})")
  logInfo m!"differential: {agree}/{progs.length} agree\ndeterministic: {det}/{mine.length}\n{cov}"
  record n agree progs.length det mine.length

@[command_elab lhEDiff] unsafe def elabLhEDiff : CommandElab := fun stx => do
  let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo stx[1])
  let (mine, refs) ← liftTermElabM do
    let mine ← elpiBatch "lh.cmd.ediffs" n
    let refs ← evalStrings (← `(($(mkIdent n) : List LambdaHoare.Test.ECase).map ECase.ref))
    pure (mine, refs)
  let mut agree : Nat := 0
  let mut det : Nat := 0
  let mut i : Nat := 0
  for m in mine, r in refs do
    let (cnt, out) := split1 m
    if cnt == 1 then det := det + 1 else logError m!"lh_ediff: case {i}: {cnt} solutions"
    if out == r then agree := agree + 1
    else logError m!"lh_ediff: case {i}: mirror {out}, LHL.evalExpr {r}"
    i := i + 1
  logInfo m!"expressions: {agree}/{refs.length} agree\ndeterministic: {det}/{mine.length}"

/-- Sum the recorded results of every `#lh_diff` in scope. -/
@[command_elab lhDiffTotal] def elabLhDiffTotal : CommandElab := fun _ => do
  let env ← getEnv
  let mut tot : Nat × Nat × Nat × Nat := (0, 0, 0, 0)
  let mut names : Array Name := #[]
  for (nm, _) in env.constants.map₁.toList ++ env.constants.map₂.toList do
    if (`LambdaHoare.Test.Results).isPrefixOf nm && nm != `LambdaHoare.Test.Results then
      names := names.push nm
  for nm in names.qsort (·.toString < ·.toString) do
    let v ← liftTermElabM do
      unsafe Meta.evalExpr (Nat × Nat × Nat × Nat) (← Meta.inferType (mkConst nm)) (mkConst nm)
    tot := (tot.1 + v.1, tot.2.1 + v.2.1, tot.2.2.1 + v.2.2.1, tot.2.2.2 + v.2.2.2)
  logInfo m!"differential: {tot.1}/{tot.2.1} agree\ndeterministic: {tot.2.2.1}/{tot.2.2.2}"

end LambdaHoare.Test
