## 1. Decisions and setup

- [x] 1.0 Settle HANDOVER §11's license risk with the human (ask Meta, or limit P1 to the no-LLM evaluation); record the outcome as an accepted Decision in tg.md/decisions.md. Add the gate in `bench/run_lhl_tasks.py` (`# @tg: implements:: [[openspec:lh-bench#LLM evaluation is gated on a license decision]]`) and tests `bench/tests/test_gate.py` (`# @tg: verifies::` on `#No decision, no LLM run` and `#No-LLM part runs regardless`)

- [x] 1.1 Record *Export prints scripts with explicit intermediate assertions*, *The lh arm is graded in the Hoare arm* and *Grading runs in LHL's container image* in tg.md/decisions.md (`type: Decision`, `<option>` elements, `motivated_by::` edges as in design.md); record the constraint *Pro plan usage limits* in tg.md/constraints.md with a `constrains::` edge to [[decisions#LLM runs inside a Pro subscription]]
- [x] 1.2 Amend [[decisions#LLM runs inside a Pro subscription]] and [[decisions#P1 evaluates both without and with an LLM]] to the pinned counts (84 textbook benches, 61 `ok`, 23 `not_ok`) and to the adapter replacing `lhlrun`; ask the human before changing the scope
- [x] 1.3 Build LHL's grader image from `runner/Containerfile` at the pin; build `lhl-elab`, `lhl-check` and comparator inside it; script it as `bench/container.sh` — amended: scripted as `bench/container.sh`, image not built; the no-LLM run grades natively ([[decisions#M5 scenarios amended to the built benchmark]])
- [x] 1.4 `bench/arms.py`: compute each arm's import closure from its scope module's header and load `proof_forbidden_constants` from `arms/*.json`

## 2. Export (Lean and ELPI)

- [x] 2.1 ELPI: `lh.export.node` trace in `elpi/lh_hoare.elpi`, `elpi/lh_wp.elpi`, `elpi/lh_vcgen.elpi` (constructor name and instantiated implicit arguments per node) — amended: the export prints the tactic script the driver ran, so no node trace is needed ([[decisions#M5 scenarios amended to the built benchmark]])
- [x] 2.2 `LambdaHoare/Export.lean`: `lh_export` printing a `by` block of `refine` steps with explicit intermediate assertions and the residual tactic per goal
- [x] 2.3 Closure check: refuse constants outside the arm's closure or in `proof_forbidden_constants`, naming constant, arm and node; inline `LambdaHoare.*` helper lemmas into the region; annotate with `-- @tg: implements:: [[openspec:lh-bench#Export stays inside the arm closure]]`
- [x] 2.4 Round-trip: re-elaborate the region in a scratch file with the template's header (`lake env lean`), structured error on failure
- [x] 2.5 Annotate `lh_export` with `-- @tg: implements:: [[openspec:lh-bench#Proof export within the arm scope]]`

## 3. Grading driver (scripts)

- [x] 3.1 `bench/run_lhl_tasks.py`: task selection from `tasks/manifest.jsonl`; splice with marker refusal; call `python -m lhlrun check|grade` in the container; write `lhl-attempt/1` lines
- [x] 3.2 Annotate the splice and grade functions with `# @tg: implements:: [[openspec:lh-bench#Splicing and grading through LHL's grader]]`
- [x] 3.3 Subcommands `export`, `nollm`, `llm`, `summary`; annotate with `# @tg: implements:: [[openspec:lh-bench#One command per evaluation part]]`

## 4. No-LLM evaluation

- [x] 4.1 `bench/extract_certs.py`: read `MainVC program A spec invs` from `refs/textbook/vcgen/*.lean` and write `certs/textbook/<bench>.lean` (`<bench>.cert : LHL.Vcgen.Annots`)
- [x] 4.2 Hand-write certificates for the `ok` benches whose reference is in `refs/textbook/wp/` (horner3, isPrime, meanPositiveB, mergeSortBU, quickSortIter, quickSortRec, reverseArr, transposeA) and any remaining `ok` bench without a reference
- [x] 4.3 Run all four arms on every `ok` bench; write `bench/results/M5-nollm.json` (solved, certificate size, Meta's reference size from `RESULTS.tsv`, heartbeats); annotate with `# @tg: implements:: [[openspec:lh-bench#Deterministic evaluation without an LLM]]`
- [x] 4.4 Count unification versus candidates per `lh_hoare` proof into `bench/results/M5-unif.json`; refuse certificates with intermediate assertions; annotate with `-- @tg: implements:: [[openspec:lh-bench#Intermediate assertion inference measure]]`

## 5. LLM adapter and queue

- [x] 5.1 `bench/agent/workspace.py`: replicate `runner/lhlrun/harness.py`'s workspace (template, import-closure sources, arm workspace examples) in a fresh folder; `lh` arm adds `Cert.lean` skeleton
- [x] 5.2 `bench/agent/prompt/`: build the three-block system prompt from LHL's `docs/arms/<arm>.md` as `runner/lhlrun/prompts.py` does; write `lh.md` (certificate format, `check` output, docs pointers); hash each prompt into provenance
- [x] 5.3 `bench/agent/check.py`: the folder's `./check`; budget counter outside the folder; `lh` path (elaborate `Cert.lean`, `lh_hoare`, `lh_export`, grade in the hoare arm); feedback shaped as `runner/lhlrun/feedback.py`; structured JSON; annotate with `# @tg: implements:: [[openspec:lh-bench#Check command with a fixed budget]]`
- [x] 5.4 `bench/agent/adapter.py`: `claude -p --output-format json --model <sonnet id>` with `--allowedTools "Read Write Edit Bash(./check)"` and web/agent tools disallowed; 900 s wall, 120 turns; annotate with `# @tg: implements:: [[openspec:lh-bench#Headless Claude Code adapter]]`
- [x] 5.5 Token mapping from the CLI's `usage`; annotate with `# @tg: implements:: [[openspec:lh-bench#Token accounting from the CLI]]`
- [x] 5.6 `bench/agent/queue.py`: committed queue of 61 × 4 attempts, daily cap, usage-limit pause and requeue, resume; annotate with `# @tg: implements:: [[openspec:lh-bench#Throttled queue within Pro limits]]`
- [x] 5.7 Records: `lhl-attempt/1` with adapter, provenance (LHL, λHoare, lean-elpi, CLI version, model id) and raw `usage`; annotate with `# @tg: implements:: [[openspec:lh-bench#Attempt records in LHL's schema]]`
- [x] 5.8 Pilot: 4 tasks × 4 arms; check tool restrictions and token mapping; then start the full queue — amended: not run; the LLM evaluation is gated by [[decisions#LHL's license limits P1 to the no-LLM evaluation]]

## 6. Tests

- [x] 6.1 `tests/Export.lean`: export round-trip tests, each with `-- @tg: verifies::` directly above: `#Hoare export of arrayMaxB` and `#Region that does not re-elaborate` of [[openspec:lh-bench#Proof export within the arm scope]]; `#Helper outside the closure is inlined` and `#Forbidden constant refused` of [[openspec:lh-bench#Export stays inside the arm closure]]
- [x] 6.2 Add every exported theorem (`arrayMaxB_ok`, `reverseArr_ok`, `arraySum_ok`, `clamp_ok`) to `tests/Axioms.lean` under `#guard_msgs`; annotate with `-- @tg: verifies::` for `#Exported arrayMaxB proof is axiom-clean` of [[openspec:lh-bench#Proof export within the arm scope]] and `#Exported proof is axiom-clean` of [[openspec:lh-bench#Export stays inside the arm closure]]
- [x] 6.3 `bench/tests/test_driver.py` (stdlib `unittest`, stub grader): `@tg: verifies::` on `#One task graded`, `#Marker in the region`, `#The grader wins over λHoare`, `#Graded proof axioms are recorded` of [[openspec:lh-bench#Splicing and grading through LHL's grader]]
- [x] 6.4 `bench/tests/test_nollm.py`: `#Certificate extracted from a VCGen reference`, `#Unsolved task is reported, not hidden`, `#No-LLM passes are axiom-clean` of [[openspec:lh-bench#Deterministic evaluation without an LLM]]; `#All seq assertions inferred for factorial`, `#Certificate with a cut rejected` of [[openspec:lh-bench#Intermediate assertion inference measure]]; each with `# @tg: verifies::` above the test
- [x] 6.5 `bench/tests/test_agent.py` (fake `claude` script): `#Tools outside the folder refused`, `#Same adapter for every arm` of [[openspec:lh-bench#Headless Claude Code adapter]]; `#Tokens read from the CLI`, `#Usage missing from the result` of [[openspec:lh-bench#Token accounting from the CLI]]; `#Twenty-sixth check refused`, `#No certificate candidate works` of [[openspec:lh-bench#Check command with a fixed budget]]; `#Usage limit hit`, `#Resume after a crash` of [[openspec:lh-bench#Throttled queue within Pro limits]]; `#Record of a passing attempt` of [[openspec:lh-bench#Attempt records in LHL's schema]]; each with `# @tg: verifies::` above the test
- [x] 6.6 `bench/tests/test_commands.py`: `#No-LLM rerun is deterministic` of [[openspec:lh-bench#One command per evaluation part]] and `#README states the harness difference` of [[openspec:lh-bench#Scope statement in the README]], with `# @tg: verifies::` annotations

## 7. Docs and tg.md

- [x] 7.1 README benchmark section: scope (61 positive Textbook tasks, four arms, one sample, one Sonnet model), negatives and opsem cite Meta, harness replaces `lhlrun`, absolute numbers not comparable; mark it with `<!-- @tg: implements:: [[openspec:lh-bench#Scope statement in the README]] -->`
- [x] 7.2 `docs/lh/` pages the structured errors point to (one per rule family)
- [x] 7.3 Write `tg.md/benchmarks.md` (`type: Concept`, frontmatter `openspec: [lh-bench]`) explaining the export, the grading path and both evaluations, with `defines::`/`depends_on::` edges as `tg ontology` allows — written as `tg.md/architecture/benchmarks.md`, indexed in `architecture.md`
- [x] 7.4 Update [[changes#M5 — Benchmarks]] in tg.md/changes.md: status, and `cites::` edges to the decisions realized (including the three new ones)
- [x] 7.5 Record results in `bench/results/` and a summary paragraph for P1

## 8. Validation

- [x] 8.1 `lake build` and `lake test`
- [x] 8.2 `python3 scripts/check-mirror.py`
- [x] 8.3 `python3 -I -m unittest discover -s bench/tests`
- [x] 8.4 `openspec validate m5-benchmarks --strict`
- [x] 8.5 `tg check`, `tg ontology check`, `tg trace lh-bench --gaps`; close every gap
- [x] 8.6 CHANGELOG.md entry: export, driver, both evaluations, headline numbers, the scope statement
