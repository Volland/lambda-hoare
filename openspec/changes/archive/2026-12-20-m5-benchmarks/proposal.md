## Why

Paper P1 claims that an agent writing only invariants and contracts, with ELPI building the rest, needs less effort than Meta's agents. M5 measures that on Meta's tasks and grader: with no LLM, and with one Claude model driving every method through one adapter on the owner's Pro plan. This change adds no trusted code: every number comes from LHL's `lhl-check` verdicts on proofs spliced into LHL's committed task templates.

**Track** A. **Milestone** M5. **Depends on** `m3-proof-layer` (`lh_wp`, `lh_hoare`, `Annots` certificates) and `m4-vcgen-opsem` (`lh_vcgen`). **Spikes relied on:** S1 (LHL and lean-elpi build together, so `lhl-elab`/`lhl-check` build in our workspace) and S3 (heartbeat costs of `rfl` evaluation facts, which set the per-check timeout).

## What Changes

- `LambdaHoare/Export.lean`: `lh_export` prints a proof built by `lh_wp`, `lh_hoare` or `lh_vcgen` as a task region that elaborates under the arm's scope module alone (`arms/<arm>.json`), helper lemmas inlined.
- `bench/run_lhl_tasks.py`: selects tasks from `tasks/manifest.jsonl`, splices regions into committed templates, runs LHL's grader (`lhl-elab`, `lhl-check`, comparator) and writes `lhl-attempt/1` records.
- No-LLM evaluation: certificates taken from `refs/textbook/vcgen/*.lean` (the `Annots` and `invs` arguments of `MainVC`) or written by hand for `refs/textbook/wp/*.lean`; per method: tasks solved, certificate size against Meta's full reference region, heartbeats, and how often unification found every `HoareP.seq` intermediate assertion `R` unaided.
- LLM evaluation: `bench/agent/` — a headless Claude Code adapter (`claude -p --output-format json`), tools limited to the task folder and one `check` command that calls LHL's grader and enforces the 25-check budget; a throttled queue; 61 positive Textbook tasks × {`lh`, `wp`, `hoare`, `vcgen`} × 1 sample, a Sonnet model, the same adapter for all four.
- README: the scope, and that the harness replaces `runner/lhlrun`.

## Capabilities

### New Capabilities
- `lh-bench`: proof export into LHL task format, the grading driver, and the two evaluations with their records.

## Decisions

- [[decisions#P1 evaluates both without and with an LLM]]
- [[decisions#LLM runs inside a Pro subscription]]
- [[decisions#Certificates are LHL Annots in Lean files]]
- [[decisions#Two layers in ELPI over the LHL kernel]]
- [[constraints#Results stay comparable with Meta's]]
- [[constraints#No paid API budget]]
- [[constraints#LHL is the only trusted semantics]]

Proposed in design.md, to record in tg.md before code: *The lh arm is graded in the Hoare arm*, *Export prints scripts with explicit intermediate assertions*, *Grading runs in LHL's container image*.

## Impact

- tg.md sections: [[changes#M5 — Benchmarks]], [[decisions#P1 evaluates both without and with an LLM]], [[decisions#LLM runs inside a Pro subscription]]; the decision text "60 positive Textbook-83 tasks" needs amending to the pinned count (84 benches: 61 `ok`, 23 `not_ok` in `refs/textbook/expected.json`).
- Binding `constrains` edges: the three constraints above.
- Requirements added: [[openspec:lh-bench#Proof export within the arm scope]], [[openspec:lh-bench#Export stays inside the arm closure]], [[openspec:lh-bench#Splicing and grading through LHL's grader]], [[openspec:lh-bench#Deterministic evaluation without an LLM]], [[openspec:lh-bench#Intermediate assertion inference measure]], [[openspec:lh-bench#Headless Claude Code adapter]], [[openspec:lh-bench#Token accounting from the CLI]], [[openspec:lh-bench#Check command with a fixed budget]], [[openspec:lh-bench#Throttled queue within Pro limits]], [[openspec:lh-bench#Attempt records in LHL's schema]], [[openspec:lh-bench#One command per evaluation part]], [[openspec:lh-bench#Scope statement in the README]].
- Code: `LambdaHoare/Export.lean`, `bench/`, `certs/textbook/`, `tests/Export.lean`, `tests/Axioms.lean`, README.
- Trust base: none touched. Meta's grader, templates and `Template.olean` are used read-only from the pinned clone.

## Out of scope

- The 23 negative Textbook tasks and the opsem arm in the LLM run: P1 cites Meta's results (decision).
- SVD-100 and CLIB-106 LLM runs (optional, later); paid API runs; Meta's `lhlrun` itself.
- More than one sample per task, or several models.
- Concurrency arms: M6.
