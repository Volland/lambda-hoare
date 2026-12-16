## Context

The execution layer is the first half of [[decisions#Two layers in ELPI over the LHL kernel]]. It is first-order clauses over a finite-state AST that run LHL programs. M2's search runs on these clauses and replays what it finds in the kernel through `LHL.Interp.run`. M4's opsem builds `BigStep` proof terms from the same clauses. So the mirror must agree with `run` exactly: the same values, the same fault kinds, the same use of the havoc oracle and the same fuel. If the fuel or oracle differ, a counterexample found in ELPI does not replay in the kernel.

What the sources fix (pinned LHL `1cd8c69`):

- `BigStep` has 39 constructors (`LHL/Core.lean:430–572`). `run` (`LHL/Interp/Sound.lean:66–162`) adds `blocked` (false `assume`) and `outOfFuel`. It takes havoc values from the oracle list, `0` when the list is empty (`:89–96`). It spends one unit of fuel per command and runs sub-commands, loop iterations and callee bodies at the remaining fuel.
- `IntBinOp.div`/`mod` are Lean's Euclidean `Int` `/` and `%` (`Core.lean:85–88`). lean-elpi's `div`/`mod` are `Int.tdiv`/`Int.tmod` (`Elpi/Core/Builtins.lean:286–289`), and lean-elpi has no bitwise builtins.
- BitVec operators compute on `BitVec w` and read the result unsigned (`BV.val`), except `bvSCast`, which reads signed (`.toInt`) (`Core.lean:139–184`, `:349–352`).
- `LHL.Interp.Fast`/`Program.exec` use `Std.HashMap`, which the kernel cannot reduce. The reference for M1 is `run`, never `frun`.

## Goals / Non-Goals

**Goals:** a clause-for-constructor mirror that `scripts/check-mirror.py` can audit; 100% agreement with `run` on the 12 example programs and about 200 random ones; `#lh_run` for humans and agents; a havoc hook that M2 fills with an enumerator.

**Non-Goals:** proof terms (M3/M4); speed beyond CI budgets; concurrency; any use of the mirror as evidence in a proof.

## Decisions

### Mirror `run`, not only `BigStep`

`lh.run Fuel Table Cmd State Oracle Outcome Deriv` follows `run`'s signature. Its 39 `done` clauses are the `BigStep` constructors. Its propagation clauses (`blocked`, `out_of_fuel`) are `run`'s match arms, and each carries the header of the arm it mirrors. The `Deriv` output is a first-order derivation tree, e.g. `d.seq_ok D1 D2`, which names the constructor used at each step. M1 uses it for traces and the mirror check, and `lh.reify.bigstep` reifies it into `BigStep` terms for M6 and the S3 fallback. Rejected: a pure `BigStep` relation without fuel, which cannot report "out of fuel" and makes M2's fuel bound meaningless in the kernel. Also rejected: mirroring `frun`, which the kernel cannot replay.

- motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]]
- motivated_by:: [[constraints#Results stay comparable with Meta's]] {note: "the kernel replays ELPI's runs through run"}

### Euclidean division and bitwise operators computed in ELPI clauses (new decision)

`lh.ediv A B Q R` derives Euclidean division from `div`/`mod`: with `r = tmod a b`, if `r < 0` then `r + |b|`, and `q` is adjusted by `∓1`. Bitwise `and`/`or`/`xor` recurse over the `w` bits of the unsigned readings with `div 2`/`mod 2`. Shifts multiply or divide by `lh.pow2 N`, and a shift amount `≥ w` gives `0` (`shl`, `lshr`) or the sign fill (`ashr`). Signed readings use `bmod`, defined as `r := a mod 2^w; if r ≥ 2^(w-1) then r - 2^w`. Rejected: calling Lean (`lean.whnf {{LHL.evalExpr …}}`) per expression, which is orders of magnitude slower in search and makes the mirror circular. Deferred: bitwise builtins in lean-elpi, which need a lean-elpi release and can replace these clauses later without changing their interface.

- motivated_by:: [[decisions#Two layers in ELPI over the LHL kernel]] {note: "as much as possible in ELPI"}

### Reflection by the route S2 chose

If S2 confirmed `deriving instance Elpi`, `LambdaHoare/Reflect.lean` converts the derived encoding to the `lh_ast` form in one pass. Otherwise `elpi/lh_reflect.elpi` holds one clause per constructor, as spike S4 prototyped. Either way, literals are normalised to ELPI `int`, and an unreadable subterm is an error, never a skip.

### Differential by observation over declared names

`State` holds functions, so outcomes are compared by observation. The test compares the outcome kind, the fault kind, `Exit.retVal`, the unused oracle, and the final values of the declared globals, arrays and `main`'s locals. These are finite, and `Program` lists them. `LHL.Interp.run` is evaluated with `#eval` in tests, which is compiled code. That is acceptable in a test, which is not a proof.

### Random programs as Lean source

`scripts/gen-random-programs.py` (fixed seed, standard library) writes `tests/Differential/Gen.lean` with about 200 `LHL.Program` values in `LHL.Notation`. Each is filtered by `#guard LHL.checkProgram p` and comes with inputs, an oracle and a fuel. The generator weights loops, calls (`retv`, `ret`, missing return), `store` out of bounds, `assume`, `havoc` and every BitVec operator so that each `BigStep` constructor is hit. Coverage per constructor is reported from `Deriv`.

```mermaid
flowchart LR
  P[Lean LHL.Program] -->|reflect: S2/S4 route| A[ELPI AST lh_ast]
  A --> R[lh.run Fuel Table Cmd State Oracle]
  E[lh.eval / lh.beval / lh.evalargs] --> R
  H[lh.havoc.choose: oracle or M2 enumerator] --> R
  R --> O[Outcome + Deriv]
  O --> CMD["#lh_run prints outcome and state"]
  O --> DIFF[tests/Differential.lean]
  REF[LHL.Interp.run, reference] --> DIFF
  CM[scripts/check-mirror.py] -.audits headers.-> R
  CM -.-> E
```

## Representative clause

`BigStep.seq_ok` (`LHL/Core.lean:539`), following `run`'s `seq` arm (`LHL/Interp/Sound.lean:139–141`):

```elpi
% BigStep.seq_ok — Core.lean:L539
lh.run N F (seq C1 C2) S H O (d.seq_ok D1 D2) :-
  N > 0, N1 is N - 1,
  lh.run N1 F C1 S H (done (ok (ok S1)) H1) D1,
  lh.run N1 F C2 S1 H1 O D2.
```

The derivation node `d.seq_ok D1 D2` stands for the Lean term `@LHL.BigStep.seq_ok F c₁ c₂ σ σ' o d₁ d₂`, of type `LHL.BigStep F (.seq c₁ c₂) σ o`. `lh.reify.bigstep` builds that term and checks it with `lean.infer`, closing the `evalExpr … = .ok v` premises of leaf constructors by `rfl`. M1 only checks that the constructor sequence recorded in `Deriv` matches the arm `run` takes, through the differential suite.

## Agent-facing design

Nothing in M1 is creative. Clauses are transcriptions of named constructors, and the mirror check holds them to their source lines. An agent adding or fixing a clause gets errors in one format, from `#lh_run`, from reflection and from the differential test:

```
lh_run: error
  rule:  BigStep.store_ok (Core.lean:L445)
  cmd:   main / seq.2 / whileDo.body / store "a" (V "i") (lit 0)
  state: i = 4, len(a) = 4
  issue: no clause applies (index out of range handled by store_oob?)
  doc:   tg.md/architecture/execution-layer.md#Store
```

Each ELPI file stays under about 400 lines and each Lean test file checks alone with `lake env lean` in seconds. `tests/Differential.lean` is split per program group.

## Risks / Trade-offs

- **Subtle BitVec semantics** (signed division overflow, shifts `≥ w`, `bvSCast` at `w = 0`) → the random generator targets each operator at the boundaries `0`, `±1`, `2^(w-1)-1`, `-2^(w-1)`, `2^w-1`, and the reference wins.
- **Fuel accounting drifts from `run`** → the "fuel runs out where run's does" scenario sweeps fuel `0..20`, and `Deriv` depth is checked against fuel.
- **Reflection cost on large benchmark programs** → measured per program. If it is slow, cache the reflected AST per constant within one file.
- **ELPI search speed for M2** → measure steps and wall time now, so M2 can size its domain.
- **LHL upstream renames** → `scripts/list-lhl-names.py` lists every LHL constant the clause headers name and fails CI if one disappears at a new pin.

**Measurements** in `bench/results/M1.json`: differential suite wall time and per-program ELPI resolution steps against `run`'s fuel use; `#lh_run` wall time on `arrayMax` with `n = 4, 64, 1024`; reflection time per example program; `BigStep` constructor coverage counts from the random suite.

## Spike outcomes (M0)

- **Reflection is by hand** ([[decisions#Reflection of LHL syntax by hand]]). `elpi/lh_ast.elpi` and `elpi/lh_reflect.elpi` exist from M0: the AST constructors are prefixed by type (`e.lit`, `b.and`, `c.seq`, `ib.add`, `bb.add`, …) because ELPI constants are global and LHL reuses short names. M1 extends `lh_ast.elpi` with `Fault`, `Exit` and states, and moves the reflection into `LambdaHoare/Reflect.lean`. The conditional in "Reflection" above is settled: no derived encoding.
- Reify clauses take `List`/`Prod` heads at a concrete universe (`{{@List.nil Nat}}`); a bare `{{@List.nil}}` leaves a level metavariable and fails `lean.defeq`.
- Nested `accumulate` inside an `.elpi` file resolves against the working directory, not the file: Lean files accumulate each `elpi/*.elpi` file explicitly.
- Reflection of the 12 example programs takes 85–168 ms each with the round trip (`bench/results/S2.json`, `S4.json`).
