# λHoare

**Hoare logic as clauses: run it, search it, prove it.**

λHoare restates Meta's [Leanified Hoare Logic](https://github.com/facebookresearch/leanified-hoare-logic)
(LHL) as λProlog clauses that run inside Lean 4 through [lean-elpi](https://github.com/Volland/lean-elpi).
One relational definition interprets programs, searches for counterexamples and builds proofs.
The same machinery then verifies safe Rust. ELPI does the work, and the Lean kernel checks every result.

> **Status: planning.** There is no code yet. This repository holds the plan of record, the design
> decisions and one OpenSpec change per milestone. The first milestone (M0, six spikes) is next.

## The idea

LHL is a small imperative language with a trusted big-step semantics in Lean 4. It has four proof
methods (operational semantics, Hoare logic, weakest preconditions, VCGen), each proved sound and
complete. In Meta's experiments an LLM agent writes the Lean proofs and the kernel checks them.

λHoare starts from one observation: LHL's *programs* have almost no binders, but its *proof rules*
are full of them. In λProlog:

- assertions are λ-terms;
- `∀σ`, `∀v` and `∀ex` premises are `pi` goals;
- procedure contracts are `=>` hypotheses;
- the intermediate assertions that an agent otherwise writes by hand (the `M` of `WpD.seq`, the `R`
  of `HoareP.seq`) are logic variables, solved by higher-order pattern unification.

So the only creative input a proof needs is the loop invariants and the contracts. That is a
*certificate*, written as LHL's own `Annots`, by a human or an LLM. Everything else is mechanical:

1. **Run it.** The clauses interpret LHL programs, and differential tests check them against LHL's
   verified interpreter.
2. **Search it.** Backtracking over inputs and `havoc` values finds counterexamples. Each one becomes
   a kernel-checked `¬ LHL.Holds spec prog`.
3. **Prove it.** Clauses build the proof term of the method's own judgment (`WpD`, `HoareP`, VCGen
   conditions, `BigStep`). Lean only checks it, and leftover arithmetic goes to `omega`/`simp`.

## Trust

λHoare adds no trusted code to the LHL side.

| Track | Trusted | Untrusted |
|---|---|---|
| A: LHL | LHL's `Core.lean` (pinned), the Lean kernel | ELPI clauses, search, proof layer, certificates |
| B: Rust | the Lean file exported from the LLBC LF signature, a small statement file, the Lean kernel | Charon translator, ELPI proof layer, certificates |

Accepted proofs use only `propext`, `Classical.choice` and `Quot.sound`. Rust `std` functions enter
as *assumed contracts*, which are hypotheses in the theorem statement and never axioms.
A failed counterexample search never means the program is correct.

## Two tracks

**Track A (LHL, comparable with Meta's results)**

| Milestone | What it delivers |
|---|---|
| M0 | Spikes S1–S6: build, reflection, kernel speed, unfolding, Charon, LF export |
| M1 | Execution layer: ELPI mirror of `evalExpr`/`BigStep`, `#lh_run`, differential tests |
| M2 | `lh_refute`: kernel-checked refutations (all 23 negative Textbook tasks) |
| M3 | Proof layer: `lh_wp`, `lh_hoare`, with intermediate assertions inferred by unification |
| M4 | `lh_vcgen` (checked against LHL's `vcj`), `lh_opsem` |
| M5 | Benchmarks through LHL's grader, with and without an LLM |
| M6 | Concurrency: interleaving search, rely-guarantee proofs |

**Track B (safe Rust, `rust/`)**

| Milestone | What it delivers |
|---|---|
| R1 | A safe-Rust semantics (Charon's LLBC) as an LF signature, exported to Lean; conformance against `rustc` and Miri |
| R2 | ELPI translator clauses for Charon's LLBC, `cargo lh`, Prusti-style `#[lh::requires]`/`#[lh::ensures]` |
| R3 | WP/Hoare-style rules over LLBC, proved sound |
| R4 | Assumed contracts for `std`, and 2–3 real crates verified end to end |

Two papers are planned: **P1** on λProlog proof search over LHL (after M5), and **P2** on a safe-Rust
semantics as an LF signature (after R4).

## Benchmarks

LHL's own grader checks λHoare's proofs. `lh_export` prints the proof as an LHL task region,
which is re-elaborated in a fresh `lean` process under the template's header and graded by LHL's
`lhl-check` in its arm. `bench/run_lhl_tasks.py` runs every step.

**No-LLM evaluation** (`bench/results/M5-nollm.json`). The 61 positive Textbook tasks run in
LHL's `wp`, `hoare` and `vcgen` arms, plus λHoare's `lh` arm (an `lh_hoare` proof graded in the
`hoare` arm). Each task gets its committed certificate (`certs/textbook/`, mostly extracted from
Meta's reference proofs) and λHoare's default automation. No LLM and no hand-written tactic is
involved:

| Arm | Solved (of 61) |
|---|---|
| `hoare` | 19 |
| `vcgen` | 19 |
| `lh` | 19 |
| `wp` | 5 |

A task counts as solved only when LHL's grader returns `pass`. An unsolved task says nothing
about the program: the certificate plus the default closers found no proof. Three benches have
no certificate (`mergeSortBU`, `quickSortIter`, `quickSortRec`). Every `R` of a `seq` in an
`lh_hoare` proof was found by unification. Certificates hold no intermediate assertion
(`bench/results/M5-unif.json`).

**LLM evaluation.** It is not run. LHL's license limits this project to the no-LLM evaluation
(see `tg.md/decisions.md`, *LHL's license limits P1 to the no-LLM evaluation*). The gate in `bench/run_lhl_tasks.py llm` refuses to
start until that decision changes. The harness is built and tested against a fake `claude`, and it
differs from Meta's in one way that matters:

- The LLM runs use a **headless Claude Code** adapter (`bench/agent/`) on the owner's Pro plan,
  with one Sonnet model and one sample per task, instead of LHL's `runner/lhlrun`.
- The scope is the 61 positive Textbook tasks in four arms. Negatives and opsem cite Meta's
  results and are not rerun.
- Only comparisons between arms run through the same adapter are meaningful. Absolute pass rates
  are **not comparable** with Meta's paper.

## Where to read

| File | What it holds |
|---|---|
| [`HANDOVER.md`](HANDOVER.md) | The plan of record: mission, architecture, milestones, risks |
| [`tg.md/overview.md`](tg.md/overview.md) | Main ideas in one page |
| [`tg.md/decisions.md`](tg.md/decisions.md) | Every accepted design decision, with rejected alternatives |
| [`tg.md/decisions-proposed.md`](tg.md/decisions-proposed.md) | Decisions proposed by each change, awaiting acceptance |
| [`tg.md/constraints.md`](tg.md/constraints.md) | Rules that bind every decision (trust bases, comparability, budget) |
| [`tg.md/glossary.md`](tg.md/glossary.md) | Terms with one exact meaning |
| [`tg.md/changes.md`](tg.md/changes.md) | The changes, each linked to the decisions it carries out |
| [`tg.md/lean-practices.md`](tg.md/lean-practices.md) | Research on Lean 4 practice and agent-friendly Lean design |
| [`openspec/changes/`](openspec/changes) | One change per milestone: proposal, design, tasks, specs |
| [`openspec/config.yaml`](openspec/config.yaml) | Project context and rules for every artifact, plus Lean/ELPI/Rust practices |
| [`docs/papers/`](docs/papers) | The LHL technical report (arXiv:2612.19763) |

`tg.md/` is a typed knowledge graph checked with the [`tg`](https://typedgraph.org) CLI
(`tg check`, `tg ontology check`). The changes are validated with `openspec validate --all --strict`.

## Planned stack

Lean 4.35.0 with Lake and no Mathlib. LHL is pinned at commit `1cd8c69`, lean-elpi at `v0.4.6`.
Track B adds Charon (pinned nightly) and stable Rust for `cargo-lh` and `lh-spec`. Scripts use
Python 3.11+ with the standard library only.

## Credits

- **Leanified Hoare Logic** by Meta Superintelligence Labs (D. Pichardie, A. Raad, P. O'Hearn and
  co-authors). λHoare depends on it as the semantics of record and never modifies it.
  Paper: [arXiv:2612.19763](https://arxiv.org/abs/2612.19763) · blog:
  [Code proof for everybody](https://research.meta.ai/blog/code-proof-for-everybody).
- **ELPI** by C. Dunchev, F. Guidi, C. Sacerdoti Coen and E. Tassi; **lean-elpi**, its Lean 4 port.
- **Charon and Aeneas** by S. Ho, J. Protzenko and contributors, for the Rust front end and the
  LLBC semantics.
- The certificate approach follows Foundational Proof Certificates (Chihani, Miller, Renaud).

λHoare is an independent project and is not affiliated with Meta.

## License

[Apache-2.0](LICENSE). See [`NOTICE`](NOTICE) for third-party attributions, including the usage
statement in LHL's license.
