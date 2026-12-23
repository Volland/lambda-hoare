import LambdaHoare.Cert
import LambdaHoare.Refute

/-!
# Candidate certificates

`lh_wp candidates:=c` and `lh_hoare candidates:=c` take `c : List (PName × List ProcAnn)`: per
procedure, candidate annotations in order.  Combinations are tried in list order (the first
procedure's candidates vary slowest).  Before a combination is tried in Lean it is filtered:

* by its shape: one invariant per loop of the procedure (ELPI refuses the rest when it matches
  invariants to loops; the same count is checked here, before any run);
* by execution: the program is run from small entry states that satisfy the goal's precondition
  (each global scalar in `{-2, …, 3}`, each array of the size its declaration gives, at most 3,
  with entries in `{-2, …, 2}`), with LHL's own `evalExpr`/`evalBExpr` and a fuel of 64 steps per
  loop and call; at every loop head reached, each candidate invariant that is decidable is
  evaluated on the body's entry state and the loop-head state, and a `false` rejects the
  candidate.  An invariant that is not decidable (a `∀` over `Nat`, say) is never rejected.

The filter is untrusted and only prunes: the combination that passes is still proved in full, and
a combination it lets through may fail in Lean.  Nothing is claimed of a program for which no
combination works.
-/

namespace LambdaHoare.Candidates

open Lean Meta Elab LambdaHoare.Cert

-- @tg: implements:: [[openspec:lh-certificates#Candidate lists tried by backtracking]]

/-- The entry state with globals `gs` and arrays `ars` (locals zero), as the filter runs it. -/
def mkState (gs : List (String × Int)) (ars : List (String × List Int)) : LHL.State :=
  { glob := { vars := fun x => (gs.lookup x.name).getD 0, arrs := fun a => (ars.lookup a.name).getD [] },
    loc := fun _ => 0 }

/-- An integer list as Lean source. -/
def listSrc (l : List Int) : String := "[" ++ ", ".intercalate (l.map toString) ++ "]"

/-- A loop head reached: procedure, loop index in pre-order (from 0), the body's entry state,
    the state at the head, and the entry state of `main` the run started from (as text). -/
structure Head where
  proc : String
  k : Nat
  s0 : LHL.State
  s : LHL.State

/-- Loops of a command (pre-order count). -/
def nloops : LHL.Cmd → Nat
  | .seq a b => nloops a + nloops b
  | .ite _ a b => nloops a + nloops b
  | .whileDo _ c => nloops c + 1
  | _ => 0

/-- What a call leaves. -/
structure CallOut where
  glob : LHL.GlobalState
  ret : Option Int

/-- A run that records loop heads; the exit is `none` on a fault, an exhausted fuel or a false
    `assume`, and the heads reached before are kept. -/
partial def exec (prog : LHL.Program) (fuel : Nat) (proc : String) (s0 : LHL.State) (k0 : Nat)
    (c : LHL.Cmd) (σ : LHL.State) (acc : Array Head) : Option LHL.Exit × Array Head :=
  match c with
  | .skip => (some (.ok σ), acc)
  | .lassign x e => match LHL.evalExpr e σ with
    | .ok v => (some (.ok (σ.updLocal x v)), acc) | .error _ => (none, acc)
  | .gassign x e => match LHL.evalExpr e σ with
    | .ok v => (some (.ok (σ.updGVar x v)), acc) | .error _ => (none, acc)
  | .store a i e => match LHL.evalExpr i σ, LHL.evalExpr e σ with
    | .ok iv, .ok v =>
      let arr := σ.glob.arrs a
      if 0 ≤ iv ∧ iv.toNat < arr.length then (some (.ok (σ.updArr a (arr.set iv.toNat v))), acc)
      else (none, acc)
    | _, _ => (none, acc)
  | .havocL x => (some (.ok (σ.updLocal x 0)), acc)
  | .havocG x => (some (.ok (σ.updGVar x 0)), acc)
  | .assert b => match LHL.evalBExpr b σ with
    | .ok true => (some (.ok σ), acc) | _ => (none, acc)
  | .assume b => match LHL.evalBExpr b σ with
    | .ok true => (some (.ok σ), acc) | _ => (none, acc)
  | .ret => (some (.ret none σ), acc)
  | .retv e => match LHL.evalExpr e σ with
    | .ok v => (some (.ret (some v) σ), acc) | .error _ => (none, acc)
  | .seq a b =>
    match exec prog fuel proc s0 k0 a σ acc with
    | (some (.ok σ'), acc) => exec prog fuel proc s0 (k0 + nloops a) b σ' acc
    | r => r
  | .ite b c₁ c₂ => match LHL.evalBExpr b σ with
    | .ok true => exec prog fuel proc s0 k0 c₁ σ acc
    | .ok false => exec prog fuel proc s0 (k0 + nloops c₁) c₂ σ acc
    | .error _ => (none, acc)
  | .whileDo b body => loop b body fuel σ acc
  | .call p args =>
    match call p args σ acc with
    | (some o, acc) => (some (.ok { glob := o.glob, loc := σ.loc }), acc)
    | (none, acc) => (none, acc)
  | .lcall x p args =>
    match call p args σ acc with
    | (some { glob, ret := some v }, acc) => (some (.ok { glob, loc := LHL.upd σ.loc x v }), acc)
    | (_, acc) => (none, acc)
where
  loop (b : LHL.BExpr) (body : LHL.Cmd) (n : Nat) (σ : LHL.State) (acc : Array Head) :
      Option LHL.Exit × Array Head :=
    let acc := acc.push { proc, k := k0, s0, s := σ }
    match n with
    | 0 => (none, acc)
    | n + 1 => match LHL.evalBExpr b σ with
      | .ok false => (some (.ok σ), acc)
      | .ok true =>
        match exec prog fuel proc s0 (k0 + 1) body σ acc with
        | (some (.ok σ'), acc) => loop b body n σ' acc
        | r => r
      | .error _ => (none, acc)
  call (p : LHL.PName) (args : List LHL.Expr) (σ : LHL.State) (acc : Array Head) :
      Option CallOut × Array Head :=
    if fuel == 0 then (none, acc) else
    match LHL.evalArgs args σ, LHL.findProc prog.procs p with
    | .ok vs, some pr =>
      let e0 := LHL.calleeEntry σ.glob pr vs
      match exec prog (fuel - 1) p.name e0 0 pr.body e0 acc with
      | (some (.ok τ), acc) => (some { glob := τ.glob, ret := none }, acc)
      | (some (.ret mv τ), acc) => (some { glob := τ.glob, ret := mv }, acc)
      | (none, acc) => (none, acc)
    | _, _ => (none, acc)

/-- The entry states of the filter: global scalars in `dom`, arrays of their declared size
    (at most 3) with entries in `-2..2`; at most `cap` states. -/
def entries (prog : LHL.Program) (cap : Nat := 4000) : Array (List (String × Int) × List (String × List Int)) := Id.run do
  let dom : List Int := [-2, -1, 0, 1, 2, 3]
  let elems : List Int := [-2, -1, 0, 1, 2]
  let mut ints : List (List (String × Int)) := [[]]
  for g in prog.ints do
    ints := ints.flatMap fun gs => dom.map fun v => gs ++ [(g.name, v)]
  let mut out := #[]
  for gs in ints do
    let σ := mkState gs []
    let mut arrs : List (List (String × List Int)) := [[]]
    for (a, size) in prog.arrays do
      let n := match LHL.evalExpr size σ with | .ok v => min v.toNat 3 | .error _ => 0
      let lists := (List.range n).foldl (fun ls _ => ls.flatMap fun l => elems.map (l ++ [·])) [[]]
      arrs := arrs.flatMap fun ars => lists.map fun l => ars ++ [(a.name, l)]
    for ars in arrs do
      if out.size < cap then out := out.push (gs, ars)
  return out

/-- The text of an entry state, as M2 prints it. -/
def entryText (e : List (String × Int) × List (String × List Int)) : String :=
  let (gs, ars) := e
  if gs.isEmpty && ars.isEmpty then "(no inputs)" else
  ", ".intercalate (gs.map (fun (x, v) => s!"{x} = {v}") ++ ars.map (fun (x, v) => s!"{x} = {listSrc v}"))

/-- `fun s₀ s => decide (inv s₀ s)` compiled, when `inv s₀ s` is decidable. -/
unsafe def compileInv (inv : Expr) : MetaM (Option (LHL.State → LHL.State → Bool)) := do
  let st := mkConst ``LHL.State
  let f? ← withLocalDeclD `s₀ st fun s0 => withLocalDeclD `s st fun s => do
    let p ← whnfR (Expr.headBeta (mkApp2 inv s0 s))
    let some inst ← (try synthInstance? (mkApp (mkConst ``Decidable) p) catch _ => pure none)
      | return none
    return some (← mkLambdaFVars #[s0, s] (mkApp2 (mkConst ``Decidable.decide) p inst))
  let some f := f? | return none
  try return some (← evalExpr (LHL.State → LHL.State → Bool)
      (← mkArrow st (← mkArrow st (mkConst ``Bool))) f)
  catch _ => return none

/-- `fun σ => decide (pre σ)` compiled, unfolding the spec's own definitions first. -/
unsafe def compilePre (pre : Expr) (unfold : Array Name) : MetaM (Option (LHL.State → Bool)) := do
  let st := mkConst ``LHL.State
  let f? ← withLocalDeclD `σ st fun σ => do
    let mut p := Expr.headBeta (mkApp pre σ)
    p ← deltaExpand p (unfold.contains ·)
    p ← Core.betaReduce p
    p ← whnfR p
    let some inst ← (try synthInstance? (mkApp (mkConst ``Decidable) p) catch _ => pure none)
      | return none
    return some (← mkLambdaFVars #[σ] (mkApp2 (mkConst ``Decidable.decide) p inst))
  let some f := f? | return none
  try return some (← evalExpr (LHL.State → Bool) (← mkArrow st (mkConst ``Bool)) f)
  catch _ => return none

/-- One combination: per procedure, the index chosen and the annotation. -/
structure Combo where
  label : String
  choice : Array (String × Nat × Nat)
  annots : Expr

/-- The combinations of a candidate list, in list order, at most `max`. -/
def combos (c : Name) (max : Nat) : MetaM (Array Combo) := do
  let ci ← getConstInfo c
  let pnTy := mkConst ``LHL.PName
  let annTy := mkConst ``LHL.Vcgen.ProcAnn
  let want := mkApp (mkConst ``List [0]) (mkApp2 (mkConst ``Prod [0, 0]) pnTy
    (mkApp (mkConst ``List [0]) annTy))
  unless ← isDefEq ci.type want do
    throwError "candidates {c} has type {ci.type}, expected List (LHL.PName × List LHL.Vcgen.ProcAnn)"
  let mut per : Array (String × Expr × Array Expr) := #[]
  for e in ← listElems (mkConst c) do
    let e ← whnf e
    let (``Prod.mk, #[_, _, pn, l]) := e.getAppFnArgs | throwError "bad candidate entry {e}"
    let (``LHL.PName.mk, #[s]) := (← whnf pn).getAppFnArgs | throwError "bad procedure name {pn}"
    per := per.push (← strOf s, pn, ← listElems l)
  let pairTy := mkApp2 (mkConst ``Prod [0, 0]) pnTy annTy
  let mut out : Array (Array (String × Nat × Nat) × List Expr) := #[(#[], [])]
  for (name, pn, anns) in per do
    let mut next := #[]
    for (ch, l) in out do
      for i in [0:anns.size] do
        let pair := mkApp4 (mkConst ``Prod.mk [0, 0]) pnTy annTy pn anns[i]!
        next := next.push (ch.push (name, i, anns.size), l ++ [pair])
    out := next.extract 0 max
  return out.map fun (ch, l) =>
    let lst := l.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) pairTy x acc)
      (mkApp (mkConst ``List.nil [0]) pairTy)
    let idx := ",".intercalate (ch.toList.map fun (_, i, _) => toString i)
    { label := s!"{c}[{idx}]", choice := ch, annots := lst }

/-- Why a combination is rejected before Lean tries it, or `none`. -/
unsafe def reject (prog : LHL.Program) (progE : Expr) (cert : Cert)
    (heads : Array (List (String × Int) × List (String × List Int) × Array Head)) :
    MetaM (Option String) := do
  let bodies ← Cmds.bodies progE
  for pc in cert.procs do
    let some n := bodies.find? (·.1 == pc.name) |>.map (·.2) | continue
    if pc.invs.size != n then
      return some s!"{pc.name}: {pc.invs.size} invariants for {n} loops"
  for pc in cert.procs do
    for k in [0:pc.invs.size] do
      let some f ← compileInv pc.invs[k]! | continue
      for (gs, ars, hs) in heads do
        for h in hs do
          if h.proc == pc.name && h.k == k && !f h.s0 h.s then
            return some s!"{pc.name}: invs[{k}] is false at the head of while{k+1}, reached from {entryText (gs, ars)}"
  let _ := prog
  return none
where
  Cmds.bodies (progE : Expr) : MetaM (Array (String × Nat)) := do
    let p ← evalExpr LHL.Program (mkConst ``LHL.Program) progE
    return (p.procs.map fun (n, pr) => (n.name, nloops pr.body)).toArray

/-- The loop heads of runs from every entry state the precondition admits. -/
unsafe def runHeads (prog : LHL.Program) (pre : LHL.State → Bool) (fuel : Nat := 64) :
    Array (List (String × Int) × List (String × List Int) × Array Head) := Id.run do
  let mut out := #[]
  for (gs, ars) in entries prog do
    let σ := mkState gs ars
    unless pre σ do continue
    let some proc := LHL.findProc prog.procs prog.main | continue
    let (_, hs) := exec prog fuel prog.main.name σ 0 proc.body σ #[]
    out := out.push (gs, ars, hs)
  return out

end LambdaHoare.Candidates
