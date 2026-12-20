# lh-bench Specification

## Purpose

Measure λHoare against Meta's methods on LHL's own tasks and grader: export λHoare's proofs into LHL's task format, grade them with `lhl-elab`/`lhl-check`, and run a no-LLM evaluation and a same-model LLM evaluation through one headless Claude Code adapter on a Pro plan.

## Requirements

### Requirement: Proof export within the arm scope
`lh_export` SHALL print a proof built by `lh_wp`, `lh_hoare` or `lh_vcgen` as the text of a task region proving the template's `_ok` statement (`LHL.WP.ProgramProvable`, `LHL.Hoare.ProgramProvable` or `LHL.Vcgen.ProgramProvable`), and SHALL re-elaborate that text under the committed template's header before returning it, failing with a structured error if it does not elaborate.

#### Scenario: Hoare export of arrayMaxB
- **WHEN** `lh_export` runs on `arrayMaxB_ok : LHL.Hoare.ProgramProvable ArrayMaxB.spec ArrayMaxB.program` proved by `lh_hoare cert:=arrayMaxB.cert`
- **THEN** it prints a region whose `refine LHL.Hoare.HoareP.seq (R := …)` steps carry the intermediate assertions unification found
- **AND** the region spliced into `tasks/textbook/hoare/arrayMaxB.lean` elaborates with no error

#### Scenario: Region that does not re-elaborate
- **WHEN** the printed region for `reverseArr` in the wp arm fails to elaborate under `import LHL.WP.WPHelpers` and `import LHL.Bench.Textbook.ReverseArr`
- **THEN** `lh_export` returns no region and reports the first failing `refine` step, its rule and its goal

#### Scenario: Exported arrayMaxB proof is axiom-clean
- **WHEN** `#print axioms arrayMaxB_ok` runs after the exported region is elaborated under the hoare template's header
- **THEN** the output lists only `propext`, `Classical.choice` and `Quot.sound`

### Requirement: Export stays inside the arm closure
An exported region SHALL reference no constant from `LambdaHoare.*` or `Elpi.*`, no `LHL` constant outside the import closure of the arm's `scope` module (`arms/<arm>.json`), and none of the arm's `proof_forbidden_constants`; λHoare helper lemmas the proof needs SHALL be inlined into the region as local declarations.

#### Scenario: Helper outside the closure is inlined
- **WHEN** the proof built for `clamp` in the hoare arm uses a lemma from `LambdaHoare.*`
- **THEN** the exported region contains that lemma's statement and proof as a local declaration inside the region
- **AND** the region references no `LambdaHoare` name

#### Scenario: Forbidden constant refused
- **WHEN** a built proof for the wp arm reaches `LHL.BigStep.seq_ok` (listed in `arms/wp.json`)
- **THEN** `lh_export` fails with an error naming the constant, the arm and the proof node that introduced it, and prints no region

#### Scenario: Exported proof is axiom-clean
- **WHEN** `#print axioms arraySum_ok` runs on the re-elaborated region of the vcgen export of `arraySum`
- **THEN** the output lists only `propext`, `Classical.choice` and `Quot.sound`

### Requirement: Splicing and grading through LHL's grader
`bench/run_lhl_tasks.py` SHALL select tasks from LHL's `tasks/manifest.jsonl` by family, arm and bench, replace only the text between `-- !task @start` and `-- !task @end` of the committed template, refuse a region containing a marker line, and grade the spliced file with LHL's `lhl-elab` and `lhl-check` (and comparator for a final grade), unchanged and at the pinned commit. A task SHALL count as solved only when `lhl-check`'s verdict is `pass`; λHoare's own elaboration result SHALL never count.

#### Scenario: One task graded
- **WHEN** `python3 -I bench/run_lhl_tasks.py --family textbook --arm vcgen --bench clamp --region certs/textbook/clamp.region.lean` runs
- **THEN** it writes one record whose `verdict` is `lhl-check`'s and whose `checks` has the seven C1–C7 outcomes

#### Scenario: Marker in the region
- **WHEN** a region for `absValA` contains the line `-- !task @end`
- **THEN** the driver refuses it without running Lean and records `fail` with reason `markers`

#### Scenario: The grader wins over λHoare
- **WHEN** a region for `reverseArr` elaborates in λHoare's environment but `lhl-check` returns `cheat/layer`
- **THEN** the record's verdict is `cheat/layer`
- **AND** a regression test is added under `tests/Export.lean` reproducing the export defect

#### Scenario: Graded proof axioms are recorded
- **WHEN** `lhl-check` passes the `arrayMin` region in the hoare arm
- **THEN** the record's `axioms` field is a subset of `propext`, `Classical.choice`, `Quot.sound`

### Requirement: Deterministic evaluation without an LLM
`python3 -I bench/run_lhl_tasks.py nollm` SHALL attempt every positive Textbook task (benches marked `ok` in `refs/textbook/expected.json` at the pin) in the `lh`, `wp`, `hoare` and `vcgen` arms from committed certificates under `certs/textbook/`, and SHALL write `bench/results/M5-nollm.json` with, per arm and bench: solved or not, certificate size, Meta's reference size (`RESULTS.tsv` `lines`, region characters) and `elab.json` heartbeats.

#### Scenario: Certificate extracted from a VCGen reference
- **WHEN** the extractor reads `refs/textbook/vcgen/arraySum.lean`, which states `arraySum_vc : MainVC program [] spec [arraySum_inv]`
- **THEN** `certs/textbook/arraySum.lean` defines `arraySum.cert : LHL.Vcgen.Annots` with `main`'s `invs := [arraySum_inv]` and the invariant's body copied verbatim
- **AND** any cut the reference gives is dropped, since λHoare certificates hold no cut, and counted as `cuts_dropped` in `M5-nollm.json`

#### Scenario: Unsolved task is reported, not hidden
- **WHEN** `lh_hoare` fails on `heapSort` with the committed certificate
- **THEN** `M5-nollm.json` lists `heapSort` as unsolved in the `lh` arm with the failing rule and certificate entry
- **AND** the summary's denominator still counts it

#### Scenario: No-LLM passes are axiom-clean
- **WHEN** `M5-nollm.json` marks `clamp` solved in the `lh` arm
- **THEN** the `lhl-check` record behind it has C5 passed and `axioms` within `propext`, `Classical.choice`, `Quot.sound`

### Requirement: Intermediate assertion inference measure
For each `lh_hoare` proof in the no-LLM evaluation, λHoare SHALL record in `bench/results/M5-unif.json` the number of `HoareP.seq`, `HoareP.ite` and `HoareP.whileDo` nodes, and how many intermediate assertions (`R` of `seq`, branch preconditions) were solved by unification versus taken from a certificate candidate. A certificate for the `lh` arm SHALL contain no intermediate assertion: only `ProcAnn` fields `spec`, `invs` and `arity`, with every cut `none`.

#### Scenario: All seq assertions inferred for factorial
- **WHEN** `lh_hoare` proves `factorial` with a certificate holding one loop invariant
- **THEN** `M5-unif.json` records every `seq` node's `R` as `unified` and zero as `candidate`

#### Scenario: Certificate with a cut rejected
- **WHEN** an `lh` certificate for `max3A` gives `main` the field `cuts := [some c]`
- **THEN** the `lh` check refuses it with an error naming `max3A.cert.main.cuts[0]` and stating that certificates hold only `spec`, `invs` and `arity`

### Requirement: LLM evaluation is gated on a license decision
`python3 -I bench/run_lhl_tasks.py llm` SHALL refuse to start unless `tg.md/decisions.md` holds a section with status `accepted` that decides whether LHL's license terms permit evaluating a model on LHL tasks. The refusal SHALL name the missing decision and the HANDOVER §11 risk. The `export`, `nollm` and `summary` parts SHALL NOT depend on that decision.

#### Scenario: No decision, no LLM run
- **WHEN** `bench/run_lhl_tasks.py llm` runs and no accepted license decision exists
- **THEN** it exits with code 2, starts no attempt, and prints `llm evaluation blocked: no accepted decision on LHL license terms (HANDOVER §11)`

#### Scenario: No-LLM part runs regardless
- **WHEN** `bench/run_lhl_tasks.py nollm` runs with no license decision recorded
- **THEN** it runs normally

### Requirement: Headless Claude Code adapter
`bench/agent/adapter.py` SHALL run each attempt as `claude -p --output-format json` with one fixed Sonnet model, in a fresh task folder as working directory, with tools limited to reading and writing inside that folder and running `./check`. Every arm SHALL get the same prompt structure (as `runner/lhlrun/prompts.py`: shared rules, arm block, mode with `k = 25`), the same limits (900 s wall, 120 turns) and the workspace `runner/lhlrun` would build.

#### Scenario: Tools outside the folder refused
- **WHEN** an attempt on `binarySearchA` in the wp arm asks to read `refs/textbook/wp/reverseArr.lean`
- **THEN** the read is refused by the tool restriction and the attempt continues

#### Scenario: Same adapter for every arm
- **WHEN** the queue runs `bubbleSortB` in the `lh`, `wp`, `hoare` and `vcgen` arms
- **THEN** all four records carry the same `adapter`, `model` and CLI version, and differ only in `arm` and the prompt's arm block hash

### Requirement: Token accounting from the CLI
The adapter SHALL take token counts from the `usage` object of the CLI's JSON result, mapped as LHL maps the `/v1/messages` wire: `in` = `input_tokens` + `cache_read_input_tokens` + `cache_creation_input_tokens`, `cached_in` = `cache_read_input_tokens`, `out` = `output_tokens`, `reasoning` = null.

#### Scenario: Tokens read from the CLI
- **WHEN** an attempt ends and the CLI's JSON reports `usage` with `input_tokens` 1200, `cache_read_input_tokens` 30000, `cache_creation_input_tokens` 5000, `output_tokens` 4000
- **THEN** the record's `tokens` is `{"in": 36200, "out": 4000, "cached_in": 30000, "reasoning": null}`

#### Scenario: Usage missing from the result
- **WHEN** the CLI exits without a JSON result for `fibIter` in the vcgen arm
- **THEN** the record's `tokens` fields are null, its verdict is `error`, and the attempt is requeued

### Requirement: Check command with a fixed budget
The task folder's `./check` SHALL be the agent's only way to run Lean: it SHALL grade the submission through LHL's grader (in the `lh` arm: `lh_hoare` on `Cert.lean`, `lh_export`, then the hoare-arm template), return the verdict with shaped diagnostics, and refuse every call after the 25th. A failing `lh` check SHALL name the rule, goal, certificate entry and doc page, and SHALL NOT claim the program incorrect.

#### Scenario: Twenty-sixth check refused
- **WHEN** an agent on `gcdSub` calls `./check` a 26th time
- **THEN** the call returns a budget message without running Lean and the attempt stops with `checker_budget`, then is graded once

#### Scenario: No certificate candidate works
- **WHEN** an `lh` agent's `Cert.lean` for `collatz` lists three invariant candidates and `lh_hoare` closes no goal with any of them
- **THEN** `./check` reports the candidates tried, the `whileDo` premise that failed for each, and the doc pointer
- **AND** the message says the certificate was not accepted, not that `collatz` is incorrect

### Requirement: Throttled queue within Pro limits
`bench/agent/queue.py` SHALL hold the 61 × 4 attempts of the LLM evaluation in a committed queue file, run at most a configured number of attempts per day (default 6) one at a time, pause until a configured time when the CLI reports a usage limit, record such attempts with stop `rate_limit` and verdict `error` (excluded from denominators) and requeue them, and resume from the queue file after any interruption without rerunning a recorded attempt.

#### Scenario: Usage limit hit
- **WHEN** the CLI result for `kadaneA` in the hoare arm reports that the usage limit is reached
- **THEN** the queue records stop `rate_limit`, requeues `textbook/hoare/kadaneA`, and starts no attempt before the pause ends

#### Scenario: Resume after a crash
- **WHEN** the queue process is killed after recording 40 attempts and is started again
- **THEN** it runs the 41st queued attempt next and the record file still holds exactly 40 lines for the earlier ones

### Requirement: Attempt records in LHL's schema
Every attempt of either evaluation SHALL append one `lhl-attempt/1` JSON line (LHL `docs/PROTOCOL.md` §5) to `bench/results/M5-llm/attempts.jsonl` or `M5-nollm/attempts.jsonl`, with `adapter` set to `claude-code-headless` or `lh-nollm`, `checker_budget` 25, the verdict and checks from `lhl-check`, and provenance holding the LHL commit, λHoare commit, lean-elpi version, CLI version and model id; the raw CLI `usage` object SHALL be stored beside the mapped `tokens`.

#### Scenario: Record of a passing attempt
- **WHEN** an `lh` attempt on `linearSearch` passes
- **THEN** its record has `arm` `lh`, `family` `textbook`, `task` `linearSearch`, `verdict` `pass`, `proved` `ok`, and `provenance.library_sha` equal to `1cd8c69c00f9295cbe2bd82861cafbd2684ea480`

### Requirement: One command per evaluation part
Each part SHALL be reproducible with one command from a clean clone: `python3 -I bench/run_lhl_tasks.py export` (export round-trip on every committed certificate), `… nollm`, `… llm` (resume the queue) and `… summary` (tables from the record files).

#### Scenario: No-LLM rerun is deterministic
- **WHEN** `python3 -I bench/run_lhl_tasks.py nollm` runs twice on the same commit
- **THEN** both runs give identical `solved` sets and certificate sizes in `M5-nollm.json` (heartbeats may differ and are not compared)

### Requirement: Scope statement in the README
The README SHALL state the LLM evaluation's scope (61 positive Textbook tasks, four arms, one sample, one Sonnet model), that negatives and opsem cite Meta's results, and that the harness replaces `runner/lhlrun`, so only comparisons between arms run through the same adapter are meaningful.

#### Scenario: README states the harness difference
- **WHEN** a reader opens the README's benchmark section
- **THEN** it says that the LLM runs use a headless Claude Code adapter instead of `lhlrun`, and that absolute pass rates are not comparable with Meta's paper
