# Lean practices

A mini-research (2026-12-16) on Lean 4 project practice without Mathlib and on designing a Lean codebase so LLM agents generate code and proofs well. [E] marks evidence-backed items, [O] opinion.

Findings that bind work are folded into `openspec/config.yaml` (apply guidance) and `CLAUDE.md`. Sources are listed per item; anecdotal reports from practitioners count as [E] only when they report what happened.

## Project practice

How to lay out, test and audit a verification-oriented Lean 4 project with no Mathlib, as LHL itself does.

1. **One small trusted file.** Keep trusted definitions in one file, as LHL's `Core.lean`; pin `lean-toolchain` and commit `lake-manifest.json`. [E] github.com/facebookresearch/leanified-hoare-logic
2. **A real `lake test`.** Point Lake's test driver at the test library so one command builds and runs every golden test. [E] Lean Zulip, "lake test"
3. **CI with `leanprover/lean-action`.** Build, test and lint, with `.lake` cached; turn the cache off when chasing a stale-cache problem. [E] github.com/leanprover/lean-action
4. **Golden tests with `#guard_msgs`** for ELPI query output, reflected ASTs, generated VCs and `#print axioms` output. Never pin heartbeat counts: they change from run to run. [E] Lean Zulip
5. **Axiom audit in CI.** Fail on `sorryAx`, any `_native` axiom or a custom axiom; add `lean4checker --fresh`. For AI- or ELPI-produced proofs, the Lean reference recommends `comparator`: a trusted challenge file stated with `sorry`, then `lake comparator --paranoid`. [E] lean-lang.org/doc/reference/latest/ValidatingProofs/
6. **No native evaluation in trusted proofs.** No `native_decide`, `decide +native`, and no `implemented_by` or `csimp` on functions that proofs reduce. Recent Lean versions surface each native computation as its own axiom. [E] same page
7. **Structural recursion or fuel for anything the kernel computes.** Definitions by well-founded recursion are irreducible by default and get stuck in the kernel; use fuel, and `decide +kernel` for large closed checks. [E] Lean reference, well-founded recursion
8. **A relational spec plus a fuel interpreter, proved to agree**, with faults as `Except`. LHL does exactly this with `BigStep` and `run`; λHoare's ELPI mirror is tested against `run`, not trusted. [E] LHL; FRO Radix talk
9. **Mathlib naming outside Mathlib**: `UpperCamelCase` types and props, `lowerCamelCase` definitions, `snake_case` theorems named after their statement (`wp_seq_iff`). Models were trained on this convention. [E] Mathlib naming guide
10. **Discipline with `@[simp]`.** Mark only lemmas that rewrite toward a chosen normal form; commit `simp only [...]` (from `simp?`); write down an attribute guide. [O]
11. **Automation: `omega`, `decide`, `grind`.** `grind` emits ordinary proof terms but is not for exploding searches; pin with `grind only [...]`. [E] Lean reference, grind
12. **Heartbeats per declaration.** Leave the global default; raise `maxHeartbeats` only locally, with a comment saying why. A rising budget means the proof needs restructuring. [O]
13. **Docstrings on every public definition and theorem**; doc-gen4 for the site. Agents read docstrings. [E, anecdotal]

## Agent-friendly design

Design choices that make LLM agents effective at writing Lean code and proofs in this project, from the LHL paper, prover papers and practitioners' reports.

1. **Annotations as data, proofs as mechanism.** In LHL, VCGen, where the agent writes only invariants, cuts and contracts, had the best success at small budgets and the lowest tokens; opsem was clearly worst. This is λHoare's certificate design. [E] arXiv 2612.19763 §4.5, §6
2. **Compositional proofs through contract tables.** Meta reports explicit modularization made proving much more automatic; agents without module boundaries got stuck. [E] Meta blog "code proof for everybody"
3. **Uniform task files.** One file per task, the statement fixed with `sorry`, a grader that checks compilation, axioms and that the statement is unchanged; meta-theorems kept out of reach. [E] LHL §4.1, §6.1
4. **Repair from checker feedback rather than resampling.** APOLLO repairs failing sub-lemmas with automation and a small LLM budget; Goedel-Prover-V2 and DeepSeek-Prover-V2 gain from self-correction and `sorry`-sketch decomposition. [E] arXiv 2505.05758, 2508.03613, 2504.21801
5. **A fast loop.** `lake env lean File.lean` for one file, and lean-lsp-mcp (`lean_goal`, `lean_diagnostic_messages`, `lean_multi_attempt`, `lean_local_search` to check a name exists); a full `lake build` only at checkpoints. [E docs, O workflow]
6. **Structured errors from our own tactics.** `lh_wp`, `lh_hoare` and `lh_refute` name the rule and goal that failed, the certificate entry involved, and the doc page; agents unstick when pointed at docs. [E, anecdotal]
7. **Worked examples for what agents avoid**: monadic code and mutual induction (e.g. the `Except` interpreter proofs). [E, anecdotal]
8. **Short proofs, small lemmas**, and CI (build, test, axiom audit) as the only judge: agents sometimes declare work done early. [E, anecdotal]
9. **Humans review statements, not proofs.** The validation docs treat unreviewed AI proofs as untrusted; spec review is the human's job. [E]
10. **Pinned toolchain and narrow credentials** for agents. [E, anecdotal]
11. **A skill file and `AGENTS.md`**, as LHL ships and as Meta's `code-proof` skill does. [O/E] github.com/facebookresearch/code-proof

## Caveats

Limits of this research: what was not verified, and which numbers come from where.

Numbers from the LHL paper come from its §6.2 with one sample per task. lean-lsp-mcp, LeanInteract and Pantograph were not tried here, and Lean-version-specific claims (native axioms, `grind`, `comparator`) must be checked against Lean 4.35 in spike S1 before CI depends on them.
