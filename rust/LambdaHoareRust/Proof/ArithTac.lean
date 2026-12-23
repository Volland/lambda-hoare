import LambdaHoareRust.Proof.Bitw

/-!
`rs_arith`: the arithmetic of the semantics' bit-level judgments, from the facts of
`Proof/Arith.lean`, `Proof/Index.lean` and `Proof/Div.lean`, closed by `omega`. Untrusted.
-/

namespace LambdaHoare.Rust.Proof
open Lean Meta Elab Tactic LambdaHoare.Rust.Llbc

/-- Arithmetic facts, as `Nat` equations, for the bit-arithmetic hypotheses in the context
(`iadd_u_ok`, `iadd_u_ovf`). -/
def arithFacts (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  for h in (← getLCtx) do
    if h.isImplementationDetail then continue
    let ty ← instantiateMVars h.type
    for (c, ar, lem) in [(``Vlen, 2, ``Vlen.spec), (``Ity_w, 2, ``Ity_w.spec), (``Nplus, 3, ``Nplus.spec), (``W8, 1, ``W8.spec),
        (``W16, 1, ``W16.spec), (``W32, 1, ``W32.spec), (``W64, 1, ``W64.spec),
        (``W128, 1, ``W128.spec), (``Iszero, 1, ``Iszero.spec), (``Nonzero, 1, ``Nonzero.spec)] do
      if ty.isAppOfArity c ar then
        let (_, g') ← g.note `harith (← mkAppM lem #[h.toExpr])
        g := g'
    if ty.isAppOfArity ``Isub 4 && (ty.getArg! 0).isConstOf ``Sgn.sg_u then
      let a := ty.getArg! 3
      let lem := if a.isAppOfArity ``Ares.ar_ok 1 then ``isub_u_ok
        else if a.isAppOfArity ``Ares.ar_ovf 1 then ``isub_u_ovf else Name.anonymous
      unless lem.isAnonymous do
        let (_, g') ← g.note `harith (← mkAppM lem #[h.toExpr])
        g := g'
    if ty.isAppOfArity ``Idiv 6 && (ty.getArg! 0).isConstOf ``Sgn.sg_u then
      let (_, g') ← g.note `harith (← mkAppM ``Idiv.u_flag #[h.toExpr])
      let (_, g') ← g'.note `harith (← mkAppM ``Udiv.spec #[← mkAppM ``Idiv.u #[h.toExpr]])
      g := g'
    if ty.isAppOfArity ``Udiv 4 then
      let (_, g') ← g.note `harith (← mkAppM ``Udiv.spec #[h.toExpr])
      g := g'
    if ty.isAppOfArity ``N2b 3 then
      let (_, g') ← g.note `harith (← mkAppM ``N2b.spec #[h.toExpr])
      g := g'
    if ty.isAppOfArity ``Cmpi 4 && (ty.getArg! 0).isConstOf ``Sgn.sg_s then
      let o := ty.getArg! 3
      let lem := if o.isConstOf ``Cmp3.c3_lt then ``Cmpi.s_lt
        else if o.isConstOf ``Cmp3.c3_eq then ``Cmpi.s_eq
        else if o.isConstOf ``Cmp3.c3_gt then ``Cmpi.s_gt else Name.anonymous
      unless lem.isAnonymous do
        let (_, g') ← g.note `harith (← mkAppM lem #[h.toExpr])
        g := g'
    let (ty, hx) ← if ty.isAppOfArity ``Cmpi 4 && (ty.getArg! 0).isConstOf ``Sgn.sg_u then
        pure (mkApp3 (mkConst ``Cmpu) (ty.getArg! 1) (ty.getArg! 2) (ty.getArg! 3),
          ← mkAppM ``Cmpi.u #[h.toExpr])
      else pure (ty, h.toExpr)
    if ty.isAppOfArity ``Cmpu 3 then
      let o := ty.getArg! 2
      let lem := if o.isConstOf ``Cmp3.c3_lt then ``Cmpu.lt
        else if o.isConstOf ``Cmp3.c3_eq then ``Cmpu.eq'
        else if o.isConstOf ``Cmp3.c3_gt then ``Cmpu.gt else Name.anonymous
      unless lem.isAnonymous do
        let (_, g') ← g.note `harith (← mkAppM lem #[hx])
        g := g'
    if ty.isAppOfArity ``Iadd 4 && (ty.getArg! 0).isConstOf ``Sgn.sg_u then
      let a := ty.getArg! 3
      let lem := if a.isAppOf ``Ares.ar_ok then ``iadd_u_ok
        else if a.isAppOf ``Ares.ar_ovf then ``iadd_u_ovf else Name.anonymous
      unless lem.isAnonymous do
        let (_, g') ← g.note `harith (← mkAppM lem #[h.toExpr])
        g := g'
  return g

/-- A closed bit string's value and width. -/
partial def bitsLit? (e : Expr) : Option (Nat × Nat) :=
  if e.isConstOf ``Bits.bnil then some (0, 0)
  else if e.isAppOfArity ``Bits.bc 2 then do
    let d ← if (e.getArg! 0).isConstOf ``Bit.k0 then some 0
      else if (e.getArg! 0).isConstOf ``Bit.k1 then some 1 else none
    let (v, w) ← bitsLit? (e.getArg! 1)
    return (2 * v + d, w + 1)
  else none

/-- A closed unary numeral's value. -/
partial def numLit? (e : Expr) : Option Nat :=
  if e.isConstOf ``Num.z then some 0
  else if e.isAppOfArity ``Num.s 1 then (numLit? (e.getArg! 0)).map (· + 1)
  else none

/-- The amounts `n` of the shifts `Shln n _ _` in the context, when literal. -/
def shiftAmounts : MetaM (Array Nat) := do
  let mut ns := #[]
  for d in (← getLCtx) do
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Shln 3 then
      if let some n := numLit? (ty.getArg! 0) then
        unless ns.contains n do ns := ns.push n
  return ns

/-- The facts of `Proof/Bitw.lean` for the shifts, masks and casts in the context. A mask's fact
needs a literal of low ones; an `or`'s, a literal left shift to split the value at. -/
def bitwFacts (g : MVarId) : MetaM MVarId := g.withContext do
  let mut g := g
  let amounts ← shiftAmounts
  let add (g : MVarId) (pf : Expr) : MetaM MVarId := return (← g.note `harith pf).2
  for h in (← getLCtx) do
    if h.isImplementationDetail then continue
    let ty ← instantiateMVars h.type
    if ty.isAppOfArity ``Shrn 4 && (ty.getArg! 0).isConstOf ``Bit.k0 then
      g ← add g (← mkAppM ``Shrn.spec #[h.toExpr])
    if ty.isAppOfArity ``Shln 3 then g ← add g (← mkAppM ``Shln.spec #[h.toExpr])
    if ty.isAppOfArity ``Resize 4 && (ty.getArg! 0).isConstOf ``Bit.k0 then
      g ← add g (← mkAppM ``Resize.spec #[h.toExpr, ← mkEqRefl (ty.getArg! 0)])
    if ty.isAppOfArity ``Andb 3 then
      if let some (m, _) := bitsLit? (ty.getArg! 1) then
        let k := Nat.log2 (m + 1)
        if m + 1 == 2 ^ k then
          let side ← mkDecideProof (← mkEq (mkNatLit (m + 1)) (← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit k]))
          g ← add g (mkAppN (← mkAppM ``Andb.mask #[h.toExpr]) #[mkNatLit k, side])
    -- a wrapping operation: `Iadd`, `Isub` or `Imul` with result `o`, and `o.Is r`
    let lem := if ty.isAppOfArity ``Iadd 4 then ``Iadd.wrap else if ty.isAppOfArity ``Isub 4 then ``Isub.wrap
      else if ty.isAppOfArity ``Imul 4 then ``Imul.wrap else Name.anonymous
    if !lem.isAnonymous && (ty.getArg! 0).isConstOf ``Sgn.sg_u && (ty.getArg! 3).isFVar then
      for h' in (← getLCtx) do
        if h'.isImplementationDetail then continue
        let ty' ← instantiateMVars h'.type
        if ty'.isAppOfArity ``Ares.Is 2 && ty'.getArg! 0 == ty.getArg! 3 then
          g ← add g (← mkAppM lem #[h.toExpr, h'.toExpr])
    if ty.isAppOfArity ``Orb 3 then
      for k in amounts do g ← add g (mkApp (← mkAppM ``Orb.add #[h.toExpr]) (mkNatLit k))
  return g

/-- Add the arithmetic facts of the context's bit arithmetic (`arithFacts`). -/
elab "rs_arith_facts" : tactic => liftMetaTactic fun g => return [← arithFacts g]

/-- `Bits.toNat` of a closed bit string, computed (checked by reduction). -/
dsimproc reduceBitsToNat (Bits.toNat _) := fun e => do
  let some (v, _) := bitsLit? (← instantiateMVars e.appArg!) | return .continue
  return .done (mkNatLit v)

/-- `Bits.len` of a closed bit string, computed. -/
dsimproc reduceBitsLen (Bits.len _) := fun e => do
  let some (_, w) := bitsLit? (← instantiateMVars e.appArg!) | return .continue
  return .done (mkNatLit w)

/-- `Num.toNat` of a closed numeral, computed. -/
dsimproc reduceNumToNat (Num.toNat _) := fun e => do
  let some n := numLit? (← instantiateMVars e.appArg!) | return .continue
  return .done (mkNatLit n)

/-- Whether a hypothesis is about numbers: the facts `omega` reads come from these. -/
def numeric (ty : Expr) : Bool :=
  (ty.find? fun e => e.isConstOf ``Bits.toNat || e.isConstOf ``Bits.len || e.isConstOf ``Val.len ||
    e.isConstOf ``Num.toNat || e.isConstOf ``Ity.width ||
    e.isConstOf ``Val.nth || e.isConstOf ``Decidable.decide).isSome

/-- Copy the numeric hypotheses (with the facts of `arithFacts`) under the names `ha_0 …`; the
state hypotheses are left alone, as they are too large to simplify. -/
def arithCopies (g : MVarId) : MetaM (MVarId × Nat) := do
  let g ← bitwFacts (← arithFacts g)
  -- every bit string is below 2 ^ its width
  let g ← g.withContext do
    let mut g := g
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      if (← instantiateMVars d.type).isConstOf ``Bits then
        let (_, g') ← g.note `harith (← mkAppM ``Bits.toNat_lt #[d.toExpr])
        g := g'
    return g
  g.withContext do
    let mut g := g
    let mut n := 0
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      unless ← isProp ty do continue
      unless numeric ty do continue
      let (_, g') ← g.note (Name.mkSimple s!"ha_{n}") d.toExpr
      g := g'
      n := n + 1
    return (g, n)

theorem mulEq {a b c d : Nat} (h1 : a = c) (h2 : b = d) : a * b = c * d := by rw [h1, h2]

/-- The products of two non-literal numbers in `e`: `omega` reads each as an unknown. -/
partial def products (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  match e with
  | .app f a =>
    let acc := products a (products f acc)
    if e.isAppOfArity ``HMul.hMul 6 && (e.getArg! 0).isConstOf ``Nat && !e.hasLooseBVars
        && (e.getArg! 4).nat?.isNone && (e.getArg! 5).nat?.isNone && !acc.contains e then acc.push e
    else acc
  | .mdata _ b => products b acc
  | _ => acc

/-- Prove `p` by `omega` from the context, or fail. -/
def byOmega (p : Expr) : TacticM Expr := withMainContext do
  let mv ← mkFreshExprMVar p
  let rest ← Lean.Elab.Term.TermElabM.run' (Lean.Elab.Tactic.run mv.mvarId! (evalTactic (← `(tactic| omega))))
  unless rest.isEmpty do throwError "open"
  instantiateMVars mv

/-- For a product `A * B`: the least literals `m`, `n` of the context with `A ≤ m` and `B ≤ n` give
the bound `A * B ≤ m * n`, which `omega` cannot find. -/
def boundProduct (f : Expr) : TacticM Unit := withMainContext do
  let mut lits : Array Nat := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ← isProp ty do continue
    if (ty.find? (·.isConstOf ``Bits.toNat)).isNone || ty.approxDepth.toNat > 40 then continue
    lits := collect ty lits
  let least (a : Expr) : TacticM (Nat × Expr) := do
    for n in lits.qsort (· < ·) do
      if let some pf ← (try some <$> byOmega (← mkAppM ``LE.le #[a, mkNatLit n]) catch _ => pure none) then
        return (n, pf)
    throwError "no bound"
  let (m, h1) ← least (f.getArg! 4)
  let (n, h2) ← least (f.getArg! 5)
  let le ← mkAppM ``LE.le #[f, mkNatLit (m * n)]
  let (_, g) ← (← getMainGoal).note `hprod (← mkAppM ``Nat.mul_le_mul #[h1, h2]) le
  replaceMainGoal [g]
where
  collect (e : Expr) (acc : Array Nat) : Array Nat :=
    match e.nat? with
    | some n => if acc.contains n then acc else acc.push n
    | none => match e with
      | .app f a => collect a (collect f acc)
      | .mdata _ b => collect b acc
      | _ => acc

/-- For a product `P * Q` of the goal and a product `A * B` of the facts `hs`: when linear
arithmetic gives `A = P` and `B = Q`, note `A * B = P * Q`. -/
def matchProducts (hs : Array Ident) : TacticM Unit := withMainContext do
  let goals := products (← instantiateMVars (← getMainTarget))
  if goals.isEmpty then return
  let mut facts := #[]
  for h in hs do
    if let some d := (← getLCtx).findFromUserName? h.getId then
      facts := products (← instantiateMVars d.type) facts
  for f in facts do
    for t in goals do
      if f == t then continue
      let saved ← saveState
      try
        let e1 ← byOmega (← mkEq (f.getArg! 4) (t.getArg! 4))
        let e2 ← byOmega (← mkEq (f.getArg! 5) (t.getArg! 5))
        let pf ← mkAppM ``mulEq #[e1, e2]
        let (_, g) ← (← getMainGoal).note `hprod pf
        replaceMainGoal [g]
        try boundProduct f catch _ => pure ()
        break
      catch _ => saved.restore

/-- Close the goal by arithmetic: the facts of the bit arithmetic in the context, the values of
literal bit strings, then `omega`, on copies of the numeric hypotheses only. -/
elab "rs_arith" : tactic => do
  let (g, n) ← arithCopies (← getMainGoal)
  replaceMainGoal [g]
  let hs : Array Ident := (Array.range n).map fun i => mkIdent (Name.mkSimple s!"ha_{i}")
  let simpTac ← `(tactic| simp only [reduceBitsToNat, reduceBitsLen, reduceNumToNat,
      Bit.val_k0, Bit.val_k1, Nat.two_pow_pos, Ity.width, Nat.reduceMod, Nat.reduceLT, Nat.lt_irrefl, true_implies,
      forall_const, decide_eq_true_eq, Int.ofNat_eq_natCast, Int.tdiv_eq_ediv, Nat.reduceAdd, Nat.reduceMul,
      Nat.reducePow, Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.mul_one] at $hs* ⊢)
  -- `decide p = true` to `p` first: once the simprocs below rewrite a literal inside `decide`,
  -- `decide_eq_true_eq` no longer applies (a postcondition's `decide (↑0 < ↑len) = true`)
  try evalTactic (← `(tactic| simp only [decide_eq_true_eq] at $hs* ⊢)) catch _ => pure ()
  try evalTactic simpTac
  catch e =>
    if (← IO.getEnv "LH_RS_TRACE").isSome then
      IO.eprintln s!"arith simp: {(← e.toMessageData.toString).take 300}"
  if (← getGoals).isEmpty then return
  -- widths: rewrite with each `Num.toNat w = <literal>`, so `2 ^ w.toNat` becomes a number
  let widths ← withMainContext do
    let mut ws : Array Ident := #[]
    for d in (← getLCtx) do
      let ty ← instantiateMVars d.type
      if let some (_, l, r) := ty.eq? then
        if l.isAppOfArity ``Num.toNat 1 && (l.getArg! 0).isFVar && r.nat?.isSome then
          ws := ws.push (mkIdent d.userName)
    return ws
  -- a bit string's width under a power, `2 ^ x.len`: when the facts fix it, rewrite it
  let pows ← withMainContext do
    let mut xs : Array Expr := #[]
    for h in hs do
      let some d := (← getLCtx).findFromUserName? h.getId | continue
      let ty ← instantiateMVars d.type
      let rec collect (e : Expr) (acc : Array Expr) : Array Expr :=
        match e with
        | .app f a =>
          let acc := collect f (collect a acc)
          if e.isAppOfArity ``HPow.hPow 6 && (e.getArg! 5).isAppOfArity ``Bits.len 1 then
            let x := (e.getArg! 5).getArg! 0
            if x.isFVar && !acc.contains x then acc.push x else acc
          else acc
        | .lam _ t b _ | .forallE _ t b _ => collect b (collect t acc)
        | .mdata _ b => collect b acc
        | _ => acc
      xs := collect ty xs
    return xs
  -- the candidate widths: the literals of the facts `y.len = n`
  let lits ← withMainContext do
    let mut ns : Array Nat := #[]
    for h in hs do
      let some d := (← getLCtx).findFromUserName? h.getId | continue
      let ty ← instantiateMVars d.type
      if let some (_, l, r) := ty.eq? then
        if l.isAppOfArity ``Bits.len 1 then
          if let some n := r.nat? then
            unless ns.contains n do ns := ns.push n
    return ns
  let mut widths := widths
  let mut k := 0
  for x in pows do
    for w in lits do
      let ok ← withMainContext do
        let ty ← mkEq (← mkAppM ``Bits.len #[x]) (mkNatLit w)
        let mv ← mkFreshExprMVar ty
        let saved ← saveState
        try
          let rest ← Lean.Elab.Term.TermElabM.run' (Lean.Elab.Tactic.run mv.mvarId! (evalTactic (← `(tactic| omega))))
          unless rest.isEmpty do throwError "open"
          let nm := Name.mkSimple s!"hw_{k}"
          let (_, g') ← (← getMainGoal).note nm (← instantiateMVars mv)
          replaceMainGoal [g']
          pure true
        catch _ => saved.restore; pure false
      if ok then
        widths := widths.push (mkIdent (Name.mkSimple s!"hw_{k}"))
        k := k + 1
        break
  for w in widths do
    if (← getGoals).isEmpty then return
    try evalTactic (← `(tactic| simp only [$w:ident, Nat.reducePow, Nat.reduceLT, Nat.reduceMul, Nat.reduceSub,
        Nat.reduceAdd, true_implies, forall_const] at $hs* ⊢))
    catch _ => pure ()
  if (← getGoals).isEmpty then return
  matchProducts hs
  try evalTactic (← `(tactic| first | omega | (split <;> omega)))
  catch e =>
    if let some f ← (IO.getEnv "LH_RS_ARITH" : IO _) then
      withMainContext do
        let h ← IO.FS.Handle.mk f .append
        for d in (← getLCtx) do
          if d.userName.toString.startsWith "ha_" then
            h.putStrLn s!"  {d.userName} : {(← ppExpr (← instantiateMVars d.type)).pretty.take 300}"
        h.putStrLn s!"  ⊢ {(← ppExpr (← instantiateMVars (← getMainTarget))).pretty.take 300}\n----"
        h.flush
    throw e

end LambdaHoare.Rust.Proof
