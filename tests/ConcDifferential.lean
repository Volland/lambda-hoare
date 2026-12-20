import Differential.Examples
import Differential.Random
import LambdaHoare.Conc.Run

/-!
# The interleaving mirror against `LHL.Interp.run`

`Cmd.toC` of each sequential test program (the 12 examples of `LHL/Examples/Programs.lean` and
the 200 generated programs of M1) runs in the step mirror; the final state or fault must equal
`LHL.Interp.run`'s. Fuel is not comparable (the reference counts nested commands, the mirror
steps), so a case whose reference run is out of fuel is skipped and counted.
-/

namespace LambdaHoare.Test
open Lean Elab Command

elpi_program lh_ctest
elpi_accumulate lh_ctest lp%{ accumulate lean. }%
elpi_accumulate lh_ctest file "../elpi/lh_ast.elpi"
elpi_accumulate lh_ctest file "../elpi/lh_reflect.elpi"
elpi_accumulate lh_ctest file "../elpi/lh_eval.elpi"
elpi_accumulate lh_ctest file "../elpi/lh_bigstep.elpi"
elpi_accumulate lh_ctest file "../elpi/lh_show.elpi"
elpi_accumulate lh_ctest file "../elpi/lh_reify.elpi"
elpi_accumulate lh_ctest file "../elpi/lh_conc_dom.elpi"
elpi_accumulate lh_ctest file "../elpi/lh_diff.elpi"
elpi_accumulate lh_ctest file "../elpi/lh_conc.elpi"
elpi_accumulate lh_ctest file "../elpi/lh_conc_search.elpi"
elpi_accumulate lh_ctest file "../elpi/lh_conc_diff.elpi"

syntax (name := lhCDiff) "#lh_cdiff " ident : command

-- @tg: implements:: [[openspec:lh-conc#Mirror agrees with the sequential reference]]
@[command_elab lhCDiff] unsafe def elabLhCDiff : CommandElab := fun stx => do
  let n ← liftCoreM (realizeGlobalConstNoOverloadWithInfo stx[1])
  let (mine, refs, descs) ← liftTermElabM do
    let sols ← Elpi.query lh_ctest s!"lh.cmd.cdiffs \{\{{n}}} Outs" querySteps
    let mine ← match sols.head? with
      | some (.ok sol) => match (sol.get? "Outs" : Option (List String)) with
        | some l => pure l
        | none => throwError "lh_cdiff: no list"
      | some (.error e) => throwError "lh_cdiff: {e}"
      | none => throwError "lh_cdiff: no clause applies"
    let refs ← evalStrings (← `(($(mkIdent n) : List LambdaHoare.Test.Case).map Case.ref))
    let descs ← evalStrings (← `(($(mkIdent n) : List LambdaHoare.Test.Case).map Case.describe))
    pure (mine, refs, descs)
  let mut agree : Nat := 0
  let mut skipped : Nat := 0
  for m in mine, r in refs, d in descs do
    if r.startsWith "out_of_fuel" then skipped := skipped + 1
    else if m == r then agree := agree + 1
    else logError m!"lh_cdiff: disagreement on {d}\n-- step mirror --\n{m}\n-- LHL.Interp.run --\n{r}"
  logInfo m!"step mirror: {agree}/{mine.length - skipped} agree ({skipped} skipped: reference out of fuel)"

end LambdaHoare.Test

namespace LambdaHoare.Test
open LHL

-- @tg: verifies:: [[openspec:lh-conc#Mirror agrees with the sequential reference#Differential on LHL examples]]
/-- info: step mirror: 33/33 agree (5 skipped: reference out of fuel) -/
#guard_msgs in
#lh_cdiff exampleCases

/-- info: step mirror: 195/195 agree (5 skipped: reference out of fuel) -/
#guard_msgs in
#lh_cdiff Gen.genCases

/-! ## Regressions: the reference wins, a fix changes clauses, never an expectation -/

/-- `a[n] := 0` with `a` of length `n`: a write out of bounds (`CStep.store_oob`), not a read. -/
def regStoreOob : Program where
  ints := ["n"]
  arrays := [("a", G "n")]
  procs := [("main", proc [] [] ("a"⟦G "n"⟧ ::= 0))]
  main := "main"

-- @tg: verifies:: [[openspec:lh-conc#Mirror agrees with the sequential reference#Reference wins on disagreement]]
def concRegressionCases : List Case := [
  { name := "regStoreOob", prog := regStoreOob, globals := [("n", 2)] },
  { name := "regStoreOob/empty", prog := regStoreOob } ]

/-- info: step mirror: 2/2 agree (0 skipped: reference out of fuel) -/
#guard_msgs in
#lh_cdiff concRegressionCases

-- The step mirror's fault for the out-of-bounds store, as `CStep.store_oob` gives it.
/-- Out = "done error writeOutOfBounds -/
#guard_msgs (substring := true) in
#elpi lh_ctest lp%{ lh.reflect.list lh.diff.case
    {{[({ name := "s", prog := regStoreOob, globals := [("n", 2)] } : LambdaHoare.Test.Case)]}} [C],
  lh.cdiff.one C Out }%

end LambdaHoare.Test
