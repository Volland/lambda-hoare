import LambdaHoare.Run

/-!
# `#lh_reify`

`#lh_reify name P (globals := …) (arrays := …) (havoc := …) (fuel := n)` runs `P`'s `main` in
the ELPI mirror, reifies the derivation of the run into an `LHL.BigStep` proof term
(`elpi/lh_reify.elpi`) and adds it as the theorem `name`:

* `name : LHL.BigStep P.table body σ₀ (.error k)` when the run faults with `k`;
* `name : ∃ o, LHL.BigStep P.table body σ₀ o` when it ends normally;

where `body` is `main`'s body and `σ₀` is `LHL.Interp.mkEntry` of the inputs. The statement
mentions only `LHL.*` and the program. The producer is untrusted: Lean elaborates the term and
the kernel checks it. A run that blocks or runs out of fuel has no derivation and is an error.
-/

namespace LambdaHoare

open Lean Elab Command

syntax (name := lhReify) "#lh_reify " ident ident lhRunOpt* : command

private def strLit (s : String) : String := (repr s).pretty

private def pairsSrc {α} [ToString α] (l : List (String × α)) : String :=
  "[" ++ ", ".intercalate (l.map fun (n, v) => s!"({strLit n}, {v})") ++ "]"

/-- The Lean source of `LHL.Interp.mkEntry P` on the given inputs. -/
def entrySrc (p : String) (gs : List (String × Int)) (ars : List (String × List Int)) : String :=
  let g := ", ".intercalate (gs.map fun (n, v) => s!"(LHL.GVar.mk {strLit n}, ({v} : Int))")
  let a := ", ".intercalate (ars.map fun (n, v) => s!"(LHL.GAVar.mk {strLit n}, ({v} : List Int))")
  s!"(LHL.Interp.mkEntry {p} (LHL.Interp.vals [{g}]) (LHL.Interp.arrs [{a}]))"

/-- The Lean source of `main`'s body of `P`. -/
def bodySrc (p : String) : String :=
  s!"(match LHL.findProc {p}.procs {p}.main with | some q => q.body | none => LHL.Cmd.skip)"

-- @tg: implements:: [[openspec:lh-exec#Mirror derivations reify to BigStep terms]]
@[command_elab lhReify] unsafe def elabLhReify : CommandElab := fun stx => do
  let thm := stx[1]
  let p := stx[2]
  let pn ← liftCoreM (realizeGlobalConstNoOverloadWithInfo p)
  let mut opts : Std.HashMap String Syntax := {}
  for o in stx[3].getArgs do
    opts := opts.insert o[1].getId.toString o[3]
  let fuel := ((opts.get? "fuel").bind (·.isNatLit?)).getD 1000
  let ev {α} [ToExpr α] (k : String) (ty : Expr) (dflt : α) : CommandElabM α := do
    match opts.get? k with
    | none => pure dflt
    | some t => liftTermElabM do
      let e ← Term.elabTermEnsuringType t (some ty)
      Term.synthesizeSyntheticMVarsNoPostponing
      Meta.evalExpr α ty (← instantiateMVars e)
  let gs : List (String × Int) ← ev "globals" (toTypeExpr (List (String × Int))) []
  let ars : List (String × List Int) ← ev "arrays" (toTypeExpr (List (String × List Int))) []
  let hs : List Int ← ev "havoc" (toTypeExpr (List Int)) []
  let pS := toString pn
  let ty := s!"LHL.BigStep (LHL.Program.table {pS}) {bodySrc pS} {entrySrc pS gs ars} _"
  let q := s!"lh.cmd.reify \{\{{pS}}} \{\{({pairsSrc gs} : List (String × Int))}} " ++
    s!"\{\{({pairsSrc ars} : List (String × List Int))}} \{\{({hs} : List Int)}} {fuel} " ++
    s!"{strLit pS} {strLit ty} S Out"
  let (prf, out) ← liftTermElabM do
    let sols ← Elpi.query lh_exec q runSteps
    match sols.head? with
    | some (.ok sol) =>
      match (sol.get? "S" : Option String), (sol.get? "Out" : Option String) with
      | some s, some o => pure (s, o)
      | _, _ => throwError "lh_reify: no proof term"
    | some (.error e) => throwError "lh_reify: {e}"
    | none => throwError "lh_reify: no clause applies"
  let base := s!"LHL.BigStep (LHL.Program.table {pS}) {bodySrc pS} {entrySrc pS gs ars}"
  let src :=
    match (out.splitOn "\n").head? with
    | some l =>
      if l.startsWith "done error " then
        let k := l.drop "done error ".length
        s!"theorem {thm.getId} : {base} (Except.error LHL.Fault.{k}) := {prf}"
      else s!"theorem {thm.getId} : ∃ o, {base} o := ⟨_, {prf}⟩"
    | none => s!"theorem {thm.getId} : ∃ o, {base} o := ⟨_, {prf}⟩"
  match Parser.runParserCategory (← getEnv) `command src with
  | .ok cmd => withRef stx (elabCommand cmd)
  | .error e => throwError "lh_reify: cannot parse the generated theorem: {e}"

end LambdaHoare
