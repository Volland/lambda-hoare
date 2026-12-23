# λHoare

**Hoare logic as clauses: run it, search it, prove it.**

Website: **[lhoare.lean4knowledge.com](https://lhoare.lean4knowledge.com)** · mini book:
[*The Little Book of λHoare*](https://lhoare.lean4knowledge.com/book/) · paper (preprint):
[doi:10.5281/zenodo.25303799](https://doi.org/10.5281/zenodo.25303799)

λHoare restates Meta's [Leanified Hoare Logic](https://github.com/facebookresearch/leanified-hoare-logic)
(LHL) as λProlog clauses that run inside Lean 4 through [lean-elpi](https://github.com/Volland/lean-elpi).
One relational definition interprets programs, searches for counterexamples and builds proofs.
The same machinery then verifies safe Rust. ELPI does the work, and the Lean kernel checks every result.

> **Status: Track A is built through M6c, without the LLM evaluation. Track B is built through R4 and R1d; `adler32` and `adler2` are verified in part.**
> Track A, on LHL @1cd8c69: all 23 negative Textbook tasks refuted, 10/10 program theorems in WP and
> Hoare, 9/9 in VCGen and opsem, and parallel quicksort and a coarse-grained GC proved by
> rely-guarantee. Track B: `cargo lh translate` turns safe Rust into Lean images and `lh_rs_wp` proves
> them, loops included. In the published crates `adler32` and `adler2`, 8 of 14 public functions are
> proved; their main checksum loops are not. The 25 assumed `std` contracts are tested against the real
> `std`, but no person has reviewed them yet. Every theorem is kernel-checked and uses at most the three
> standard axioms. It is about the program under LHL's semantics or our Rust semantics, which is
> conformance-tested against `rustc` and Miri. "Not refuted" never means "correct".

## The idea

LHL is a small imperative language with a trusted big-step semantics in Lean 4. It comes with three
program logics (Hoare logic, weakest preconditions and verification-condition generation), each proved
sound and relatively complete, and a fourth method that reasons on the operational semantics directly.
The kernel checks every proof, and an LLM agent is only an untrusted helper.

The methods differ in what the agent does. In the Hoare and WP methods the agent drives the derivation
itself, one rule application at a time. The intermediate assertions are already Lean metavariables,
fixed by the agent's later steps, but the agent still chooses each rule, keeps the goals in order and
closes every side goal. In VCGen the agent writes loop invariants and optional *cuts*, then proves the
generated conditions.

λHoare starts from one observation: once the invariants are known, the derivation is fixed by the
program's syntax, and only the side goals need reasoning. λProlog was designed for exactly this kind of
syntax-directed derivation. LHL's *programs* have almost no binders, but its *proof rules* are full of
them, and in λProlog:

- assertions are λ-terms;
- `∀σ`, `∀v` and `∀ex` premises are `pi` goals;
- procedure contracts are `=>` hypotheses;
- the intermediate assertions (the `M` of `WpD.seq`, the `R` of `HoareP.seq`) are logic variables,
  solved by higher-order pattern unification.

The aim is that the only creative input a proof needs is the loop invariants and the contracts. That is
a *certificate*, written as LHL's own `Annots`, by a human or an LLM. From it, the clauses build the
whole derivation with no agent in the loop, and a fixed closer per method takes the side goals. A task
whose side goals need a lemma the closer cannot find fails by design, and such failures are reported by
cause. The clauses are used three ways:

1. **Run it.** The clauses interpret LHL programs, and differential tests check them against LHL's
   verified interpreter.
2. **Search it.** Backtracking over inputs and `havoc` values finds counterexamples. Each one becomes
   a kernel-checked `¬ LHL.Holds spec prog`.
3. **Prove it.** Clauses build the proof term of the method's own judgment (`WpD`, `HoareP`, VCGen
   conditions, `BigStep`). Lean only checks it. Leftover side goals go to the method's fixed closer,
   plus an optional `using` tactic.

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
| M5 | Benchmarks through LHL's grader without an LLM; the LLM harness is built but not run |
| M6 | Concurrency: interleaving search and kernel-checked refutations of LHLConc programs |
| M6b | Rely-guarantee proofs for parallel quicksort and the coarse GC |
| M6c | A faster interleaving search (70 to 21 ms per configuration); it still does not find the GC mutants unaided |

**Track B (safe Rust, `rust/`)**

| Milestone | What it delivers |
|---|---|
| R1 | A safe-Rust semantics (Charon's LLBC) as an LF signature, exported to Lean; conformance against `rustc` and Miri |
| R2 | ELPI translator clauses for Charon's LLBC, `cargo lh`, Prusti-style `#[lh::requires]`/`#[lh::ensures]` |
| R1b, R1c | The Rust semantics is deterministic, and total on loop-free code without calls, over well-formed inputs |
| R3 | WP rules over LLBC, proved sound; `lh_rs_wp` |
| R4 | Assumed contracts for `std`; `adler32` and `adler2` verified in part (8 of 14 public functions) |
| R1d | Contracts that see the value behind a `&` argument (`Vec::len`, `Option::is_some`, …) |

## Papers

- **P1**, *Hoare Logic as Clauses: λProlog Proof Search over Leanified Hoare Logic*. Preprint on Zenodo,
  version draft-2026-12-16, CC BY 4.0:
  [doi:10.5281/zenodo.25303799](https://doi.org/10.5281/zenodo.25303799). The final results are not in it yet;
  to cite the latest version, use [doi:10.5281/zenodo.25303798](https://doi.org/10.5281/zenodo.25303798).
- **P2**, on a safe-Rust semantics as an LF signature, is planned.

```bibtex
@misc{pavlyshyn2026clauses,
  author    = {Pavlyshyn, Volodymyr},
  title     = {Hoare Logic as Clauses: {λProlog} Proof Search over Leanified Hoare Logic},
  year      = {2026},
  publisher = {Zenodo},
  note      = {Preprint, version draft-2026-12-16},
  doi       = {10.5281/zenodo.25303799},
  url       = {https://doi.org/10.5281/zenodo.25303799}
}
```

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

## Concurrency

`lh_conc_refute` proves `¬ LHL.Conc.CHolds spec prog` for programs of LHL's concurrent language
(LHLConc). ELPI searches interleavings of the small-step semantics, bounded by preemptions, and
the kernel replays the execution it finds as a `Reach` derivation. It refutes a lost update in
RacyCounter and a quicksort whose two threads sort overlapping ranges. For two unsafe variants of
Dijkstra's on-the-fly garbage collector, the witness has to be given with `lh_conc_refute from`
(141 and 349 steps), because the search does not reach them, even after the speedup of M6c. When the search finds
nothing, it reports its bounds: entry states, `havoc` values, fuel, preemption bound and
configurations explored. "Not refuted within these bounds" never means the program is correct.
See [`docs/lh/conc-opsem.md`](docs/lh/conc-opsem.md).

`lh_rg (cert := c)` proves `LHL.Conc.RG.ProgramProvable spec prog` from a rely-guarantee
certificate `c : RGCert`. A certificate gives thread specs, loop invariants, cuts, ghost moves and
lemmas. ELPI writes the script that applies LHL's rely-guarantee rules backwards, and the kernel
checks the term. Parallel quicksort and the coarse-grained on-the-fly GC are proved this way, and
LHL's grader passes both in the conc-rg arm. Their certificates take their lemma libraries from
Meta's reference proofs and are about as long as them (`bench/results/M6b.json`). Each is a
theorem about the program under LHL's semantics. See [`docs/lh/conc-rg.md`](docs/lh/conc-rg.md).

## Safe Rust

`cargo lh translate` runs Charon and turns each function into a Lean image, with its contract from
`#[lh_spec::requires]` and `#[lh_spec::ensures]`. `lh_rs_wp` proves `FnHolds ext F g spec`: from every
argument the precondition admits, `g` does not panic, does not get stuck, and meets its postcondition.
A loop needs one invariant in a certificate. `ext` lists the assumed `std` contracts, and
`#lh_rs_assumptions` prints them for a theorem.

Proved so far: `sum_slice`, `max_index` and other small functions, 5 of 8 public functions of `adler32`
1.2.0 and 3 of 6 of `adler2` 2.0.1. The main loops of both crates are not verified. The reports are in
[`rust/case-studies/`](rust/case-studies), the contracts and their limits in
[`rust/docs/std.md`](rust/docs/std.md).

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
