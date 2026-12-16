## Why

λHoare's first claim is "run it": one relational definition of LHL's semantics, in λProlog clauses, that interprets programs exactly as LHL does. M2's counterexample search and M4's opsem proofs both run on these clauses. So the clauses must first agree with LHL's verified interpreter `LHL.Interp.run` on every program we can produce. If they do not, the reference wins.

Track A. Milestone **M1**. Depends on `m0-spikes`. Relies on S1 (the build), S2 and S4 (the reflection route: derived or by hand) and S3 (fuel sizes for the differential suite). **Trust base:** none is touched. The execution layer is untrusted. It produces no theorem, and nothing in it is ever cited by a proof.

## What Changes

- `elpi/lh_ast.elpi`: the first-order AST of all of `LHL/Core.lean`'s syntax: identifiers, the five operator types, `Expr` (11 forms), `BExpr` (7), `Cmd` (15), `Proc`, `Program`, `Fault` (7 kinds), `Exit` and outcomes. States are `st Globals Arrays Locals`, finite maps that read 0 (scalars) or `[]` (arrays) when absent.
- `elpi/lh_eval.elpi`: one clause block per case of `evalExpr`, `evalBExpr` and `evalArgs`. It covers left-to-right faults, short-circuit `and`/`or`, Euclidean `div`/`mod`, and BitVec operators by their `Int` reading: unsigned `a mod 2^w`, signed `(BitVec.ofInt w a).toInt`, which is `Int.bmod a (2^w)`.
- `elpi/lh_bigstep.elpi`: one clause per `BigStep` constructor (39). It counts fuel as `LHL.Interp.run` does and has three outcomes: `done`, `blocked` and `out_of_fuel`. `havoc` takes its value from an oracle list (0 when the list is empty) or from an enumerator that M2 supplies.
- `elpi/lh_reflect.elpi` (or derived instances, as S2 decided): Lean `LHL.Program` → ELPI AST.
- `LambdaHoare/Run.lean`: `#lh_run prog (globals := …) (arrays := …) (havoc := …) (fuel := …)`.
- `scripts/check-mirror.py`: every constructor and evaluation case has exactly one clause headed `% <Judgment>.<ctor> — Core.lean:L<n>`, with the right line.
- `scripts/gen-random-programs.py` and `tests/Differential.lean`: the 12 programs of `LHL/Examples/Programs.lean` and about 200 random well-formed programs, compared with `LHL.Interp.run` on the same inputs, oracle and fuel.

## Capabilities

### New Capabilities
- `lh-exec`: the ELPI execution layer (AST, evaluation, big-step mirror, reflection), `#lh_run`, and the mirror and differential checks.

## Decisions

- [[decisions#Two layers in ELPI over the LHL kernel]]: this change builds its first-order execution layer.
- [[constraints#LHL is the only trusted semantics]]: the mirror is tested against LHL, never trusted.
- [[constraints#Results stay comparable with Meta's]]: values, faults and fuel agree with Meta's interpreter, so M2's counterexamples replay in the kernel unchanged.

## Impact

- tg.md sections: `changes#M1 — Execution layer`, `glossary#Execution layer`, and a new `tg.md/architecture/execution-layer.md` (frontmatter `openspec: [lh-exec]`). One decision to record from design.md: *Euclidean division and bitwise operators computed in ELPI clauses*.
- Requirements added: [[openspec:lh-exec#Core syntax in ELPI]], [[openspec:lh-exec#Expression evaluation mirrors evalExpr]], [[openspec:lh-exec#Big-step mirror with fuel]], [[openspec:lh-exec#Havoc choices]], [[openspec:lh-exec#Reflection of Lean programs]], [[openspec:lh-exec#Run command]], [[openspec:lh-exec#Mirror coverage check]], [[openspec:lh-exec#Differential agreement with LHL Interp]].
- Files: `elpi/lh_{ast,eval,bigstep,reflect}.elpi`, `LambdaHoare/{Reflect,Run}.lean`, `scripts/{check-mirror,gen-random-programs,list-lhl-names}.py`, `tests/{Mirror,Differential}.lean`, CI step `python3 scripts/check-mirror.py`.

## Out of scope

- Counterexample search and `lh_refute` (M2). Proof terms of any judgment (M3, M4). The execution layer's results are never used as evidence in a proof.
- Concurrency (`LHLConc`, M6). Performance beyond the differential suite finishing in CI.
- `LHL.Interp.Fast` and `Program.exec`. They use `Std.HashMap`, which the kernel cannot reduce, so they are no reference for kernel replay.
