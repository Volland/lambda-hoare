import Elpi
import Common.Measure

/-!
S6: an LLBC fragment as an LF signature, exported to Lean inductive families.

Fragment: one value type (`i32`, non-negative literals in unary), one enum (`Opt`), `Box`,
`&mut` into a heap of owned values, `let`, `match` on the enum, and evaluation to a value or a
panic. Big-step, heap-threading.

Finding (S6): lean-elpi's export keeps only premises that *extend the context* (`pi x\ … -> …`);
a premise that instantiates a binder (`eval (F V) R`, substitution semantics) is "outside the
exportable fragment". So `let` and `match` arms are evaluated *environment-style*: the bound
variable is a fresh `x` with the hypothesis `binds x V`, which the export turns into a value
context `Γ` and a `Lookup`. This is the shape R1 must use for every binder.
-/

open Elpi.LFCmd

-- @tg: implements:: [[openspec:lh-workspace#LF export of an LLBC fragment]]
lf_signature llbc lp%{
#lf
% unary numbers. Names avoid `nat` and `hlookup`: the export emits `Llbc.Nat` (shadowing Lean's `Nat`
% in the generated code) and its own context `Llbc.Lookup`.
% unary naturals (i32 literals of the fragment, heap locations)
num : type.
z : num.
s : num -> num.

% values: i32, Opt::None / Opt::Some, Box, &mut (a heap location), ()
val : type.
vint : num -> val.
vnone : val.
vsome : val -> val.
vbox : val -> val.
vref : num -> val.
vunit : val.

% the heap: owned values by location
heap : type.
hnil : heap.
hcons : val -> heap -> heap.

hlookup : heap -> num -> val -> type.
lk_z : hlookup (hcons V H) z V.
lk_s : hlookup (hcons W H) (s N) V <- hlookup H N V.

hupdate : heap -> num -> val -> heap -> type.
up_z : hupdate (hcons W H) z V (hcons V H).
up_s : hupdate (hcons W H) (s N) V (hcons W H2) <- hupdate H N V H2.

halloc : heap -> val -> num -> heap -> type.
al_nil : halloc hnil V z (hcons V hnil).
al_cons : halloc (hcons W H) V (s N) (hcons W H2) <- halloc H V N H2.

% expressions
exp : type.
lit : val -> exp.
some : exp -> exp.
boxnew : exp -> exp.
unbox : exp -> exp.
mkref : exp -> exp.
read : exp -> exp.
write : exp -> exp -> exp.
let : exp -> (exp -> exp) -> exp.
matchopt : exp -> exp -> (exp -> exp) -> exp.
panic : exp.

res : type.
ok : val -> res.
panicked : res.

binds : exp -> val -> type.

eval : heap -> exp -> heap -> res -> type.
ev_var : eval H X H (ok V) <- binds X V.
ev_lit : eval H (lit V) H (ok V).
ev_panic : eval H panic H panicked.
ev_some : eval H (some E) H1 (ok (vsome V)) <- eval H E H1 (ok V).
ev_some_p : eval H (some E) H1 panicked <- eval H E H1 panicked.
ev_box : eval H (boxnew E) H1 (ok (vbox V)) <- eval H E H1 (ok V).
ev_box_p : eval H (boxnew E) H1 panicked <- eval H E H1 panicked.
ev_unbox : eval H (unbox E) H1 (ok V) <- eval H E H1 (ok (vbox V)).
ev_unbox_p : eval H (unbox E) H1 panicked <- eval H E H1 panicked.
ev_mkref : eval H (mkref E) H2 (ok (vref L)) <- eval H E H1 (ok V) <- halloc H1 V L H2.
ev_mkref_p : eval H (mkref E) H1 panicked <- eval H E H1 panicked.
ev_read : eval H (read E) H1 (ok V) <- eval H E H1 (ok (vref L)) <- hlookup H1 L V.
ev_read_p : eval H (read E) H1 panicked <- eval H E H1 panicked.
ev_write : eval H (write E1 E2) H3 (ok vunit)
  <- eval H E1 H1 (ok (vref L)) <- eval H1 E2 H2 (ok V) <- hupdate H2 L V H3.
ev_write_p1 : eval H (write E1 E2) H1 panicked <- eval H E1 H1 panicked.
ev_write_p2 : eval H (write E1 E2) H2 panicked <- eval H E1 H1 (ok (vref L)) <- eval H1 E2 H2 panicked.
ev_let : eval H (let E (x\ F x)) H2 R
  <- eval H E H1 (ok V) <- (pi x:exp\ binds x V -> eval H1 (F x) H2 R).
ev_let_p : eval H (let E (x\ F x)) H1 panicked <- eval H E H1 panicked.
ev_match_none : eval H (matchopt E E1 (x\ F x)) H2 R <- eval H E H1 (ok vnone) <- eval H1 E1 H2 R.
ev_match_some : eval H (matchopt E E1 (x\ F x)) H2 R
  <- eval H E H1 (ok (vsome V)) <- (pi x:exp\ binds x V -> eval H1 (F x) H2 R).
ev_match_p : eval H (matchopt E E1 (x\ F x)) H1 panicked <- eval H E H1 panicked.
}%

set_option Elab.async false

-- @tg: verifies:: [[openspec:lh-workspace#LF export of an LLBC fragment#Fragment exports to Lean inductive families]]
#measure "lf_export" in lf_export llbc

/-! `fn reset(o: &mut Opt<Box<i32>>) { match *o { None => (), Some(_) => *o = None } }`, called on
a fresh `&mut Opt::Some(Box::new(5))`, then `*o` is read back. -/

-- @tg: verifies:: [[openspec:lh-workspace#LF export of an LLBC fragment#One program is proved safe]]
#measure "lf_certify reset_some" in
lf_certify llbc reset_some lp%{
  eval hnil
    (let (mkref (some (boxnew (lit (vint (s (s (s (s (s z))))))))))
      o\ let (matchopt (read o) (lit vunit) (b\ write o (lit vnone))) (u\ read o))
    H R }%


/-! The all-outcomes theorem: *every* derivation from the empty heap ends in `ok vnone`, so the
program never panics. Proved by inversion (`cases`) on the exported families, which shows R3
can reason over the export by inversion, not only by search. -/

open Lean Elab Tactic Meta in
/-- `inv_families [F₁, …]`: repeatedly `cases` on any hypothesis whose type is headed by one of
the families, in every goal, until no hypothesis of those families is left. -/
elab "inv_families " "[" fs:ident,* "]" : tactic => do
  let fams ← fs.getElems.mapM fun f => realizeGlobalConstNoOverloadWithInfo f
  let rec step (g : MVarId) : MetaM (Option (List MVarId)) := g.withContext do
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if let some c := ty.getAppFn.constName? then
        if fams.contains c then
          try
            let subs ← g.cases d.fvarId
            return some (subs.toList.map (·.mvarId))
          catch _ => continue
    return none
  let rec loop : Nat → List MVarId → MetaM (List MVarId)
    | 0, gs => pure gs
    | n + 1, gs => do
      let mut out := []
      let mut progress := false
      for g in gs do
        match ← step g with
        | some subs => out := out ++ subs; progress := true
        | none => out := out ++ [g]
      if progress then loop n out else pure out
  let gs ← loop 10000 (← getGoals)
  setGoals gs

def resetProg : Llbc.Exp 0 :=
  (Llbc.Exp.lit (Llbc.Val.vint Llbc.Num.z.s.s.s.s.s)).boxnew.some.mkref.let
    (((Llbc.Exp.var Llbc.Var.zero).read.matchopt (Llbc.Exp.lit Llbc.Val.vunit)
          ((Llbc.Exp.var Llbc.Var.zero.succ).write (Llbc.Exp.lit Llbc.Val.vnone))).let
      (Llbc.Exp.var Llbc.Var.zero.succ).read)

#measure "inversion reset_never_panics" in
theorem reset_never_panics (H : Llbc.Heap) (R : Llbc.Res)
    (h : Llbc.Eval Llbc.Ctx.nil Llbc.Heap.hnil resetProg H R) : R = Llbc.Res.ok Llbc.Val.vnone := by
  unfold resetProg at h
  inv_families [Llbc.Eval, Llbc.Hlookup, Llbc.Hupdate, Llbc.Halloc, Llbc.Binds, Llbc.Lookup]
  all_goals rfl

-- The size of the export: families and constructors.
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let fams := env.constants.toList.filterMap fun (n, c) =>
    match c with
    | .inductInfo i => if (`Llbc).isPrefixOf n then some (n, i.ctors.length) else none
    | _ => none
  let ctors := fams.foldl (· + ·.2) 0
  IO.println s!"MEASURE {Json.compress (Json.mkObj [("name", "export size"), ("wall_ms", 0), ("families", toJson fams.length), ("constructors", toJson ctors)])}"
