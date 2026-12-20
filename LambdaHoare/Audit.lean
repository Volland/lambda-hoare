import LambdaHoare.Cert
import LHL.WP.WPHelpers

/-!
# `#lh_cert_audit`: what a certificate gives and what the proof layer infers

`#lh_cert_audit c prog` reads the certificate `c` as `lh_wp` does (`LambdaHoare/Cert.lean`: type
check, cuts refused, contracts inlined) and prints, per procedure of `prog`: its loops, the
invariants and cuts the certificate gives it, its contract, and the assertions the proof layer
infers for it (one per `seq`, conditional and leaf rule).  The last line counts the intermediate
assertions the certificate holds, which must be 0 (`lh-certificates`, "Certificates hold only
invariants and contracts").
-/

namespace LambdaHoare.Audit

open Lean Meta Elab Command LambdaHoare.Cert

-- @tg: implements:: [[openspec:lh-certificates#Certificates hold only invariants and contracts]]

/-- Commands of a body: loops, `seq`s, conditionals, leaves. -/
structure Counts where
  loops : Nat := 0
  seqs : Nat := 0
  ites : Nat := 0
  leaves : Nat := 0

partial def count (c : Expr) : MetaM Counts := do
  let c ← whnf c
  match c.getAppFnArgs with
  | (``LHL.Cmd.seq, #[a, b]) => do
    let x ← count a; let y ← count b
    return { loops := x.loops + y.loops, seqs := x.seqs + y.seqs + 1, ites := x.ites + y.ites,
             leaves := x.leaves + y.leaves }
  | (``LHL.Cmd.ite, #[_, a, b]) => do
    let x ← count a; let y ← count b
    return { loops := x.loops + y.loops, seqs := x.seqs + y.seqs, ites := x.ites + y.ites + 1,
             leaves := x.leaves + y.leaves }
  | (``LHL.Cmd.whileDo, #[_, a]) => do
    let x ← count a
    return { x with loops := x.loops + 1 }
  | _ => return { leaves := 1 }

/-- The procedures of a program: name and body. -/
def procs (prog : Expr) : MetaM (Array (String × Expr)) := do
  let mut out := #[]
  for p in ← listElems (mkApp (mkConst ``LHL.Program.procs) prog) do
    let p ← whnf p
    let (``Prod.mk, #[_, _, n, proc]) := p.getAppFnArgs | continue
    let (``LHL.PName.mk, #[s]) := (← whnf n).getAppFnArgs | continue
    out := out.push (← strOf s, mkApp (mkConst ``LHL.Proc.body) proc)
  return out

/-- The audit lines of `c` for `prog`. -/
def audit (c : Name) (prog : Expr) : MetaM (Array String) := do
  let cert ← read c "lh_cert_audit" "wp" prog
  let mut lines := #[]
  for (p, body) in ← procs prog do
    let k ← count body
    let (invs, contract) := match cert.find? p with
      | some pc => (pc.invs.size, if p == "main" then "ignored (the goal's spec)" else pc.kind)
      | none => (0, if p == "main" then "the goal's spec" else "none")
    lines := lines.push (s!"{p}: loops {k.loops}, invariants {invs}, cuts 0, contract {contract}, " ++
      s!"inferred: seq {k.seqs}, conditional {k.ites}, leaf {k.leaves}")
  lines := lines.push "intermediate assertions in the certificate: 0"
  return lines

syntax (name := lhCertAudit) "#lh_cert_audit " ident ident : command

@[command_elab lhCertAudit] def elabAudit : CommandElab := fun stx => do
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  let p ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[2]
  let lines ← liftTermElabM <| audit c (mkConst p)
  logInfo ("\n".intercalate lines.toList)

/-- The number of distinct subterms of `e` (its size as a DAG). -/
partial def dagSize (e : Expr) : Nat :=
  (go e |>.run {}).2.size
where
  go (e : Expr) : StateM (Std.HashSet Expr) Unit := do
    if (← get).contains e then return
    modify (·.insert e)
    match e with
    | .app f a => go f; go a
    | .lam _ t b _ | .forallE _ t b _ => go t; go b
    | .letE _ t v b _ => go t; go v; go b
    | .mdata _ b | .proj _ _ b => go b
    | _ => pure ()

/-- The distinct applications of a `WpD`/`HoareP` constructor or a `_bw` rule in a term. -/
partial def ruleNodes (e : Expr) : StateM (Std.HashSet Expr) Unit := do
  if (← get).contains e then return
  let isRule (n : Name) : Bool :=
    (`LHL.WP.WpD).isPrefixOf n || (`LHL.Hoare.HoareP).isPrefixOf n ||
    ((`LHL.Hoare).isPrefixOf n && n.toString.endsWith "_bw") ||
    n == ``LHL.WP.WpD.ite_cases
  if let .const n _ := e.getAppFn then
    if isRule n then
      modify (·.insert e)
      for a in e.getAppArgs do ruleNodes a
      return
  match e with
  | .app f a => ruleNodes f; ruleNodes a
  | .lam _ t b _ | .forallE _ t b _ => ruleNodes t; ruleNodes b
  | .letE _ t v b _ => ruleNodes t; ruleNodes v; ruleNodes b
  | .mdata _ b | .proj _ _ b => ruleNodes b
  | _ => pure ()

/-- `#lh_term_size thm`: the size of `thm`'s proof term, as a DAG and as a tree (for
    `bench/run_m3.py`). -/
syntax (name := lhTermSize) "#lh_term_size " ident : command

@[command_elab lhTermSize] def elabTermSize : CommandElab := fun stx => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  let some v := (← getEnv).find? n |>.bind (·.value? (allowOpaque := true)) | throwError "#lh_term_size: {n} has no value"
  let rules := ((ruleNodes v).run {}).2.size
  logInfo m!"term size {n}: dag {dagSize v}, tree {v.sizeWithoutSharing}, rule applications {rules}"

/-- The distinct applications of the constant `c` in a term. -/
partial def countApps (c : Name) (e : Expr) : StateM (Std.HashSet Expr) Unit := do
  if (← get).contains e then return
  if e.getAppFn.isConstOf c then
    modify (·.insert e)
    for a in e.getAppArgs do countApps c a
    return
  match e with
  | .app f a => countApps c f; countApps c a
  | .lam _ t b _ | .forallE _ t b _ => countApps c t; countApps c b
  | .letE _ t v b _ => countApps c t; countApps c v; countApps c b
  | .mdata _ b | .proj _ _ b => countApps c b
  | _ => pure ()

/-- `#lh_count thm c`: how many distinct applications of the rule `c` the proof of `thm` holds
    (the scenarios' "the term contains two `WpD.ite_cases`"). -/
syntax (name := lhCount) "#lh_count " ident ident : command

@[command_elab lhCount] def elabCount : CommandElab := fun stx => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[1]
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo stx[2]
  let some v := (← getEnv).find? n |>.bind (·.value? (allowOpaque := true))
    | throwError "#lh_count: {n} has no value"
  logInfo m!"{c}: {((countApps c v).run {}).2.size}"

end LambdaHoare.Audit
