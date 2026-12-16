---
type: Concept
openspec: [lh-bench]
---
# Benchmarks

λHoare's proofs are graded by LHL's own grader: `lh_export` prints a task region, a fresh `lean` process re-elaborates it under the template's header, and `lhl-check` judges it in its arm.

Every number in `bench/results/` comes from LHL's grader, never from λHoare's own elaboration. A solved task is one the grader passed. An unsolved task says nothing about the program. The commands are in `bench/run_lhl_tasks.py` (`export`, `nollm`, `llm`, `summary`).

## Export

`lh_export` runs `lh_wp`, `lh_hoare` or `lh_vcgen` while recording the script it executes, then prints that script as the task region.

- defines:: [[openspec:lh-bench#Proof export within the arm scope]]
- defines:: [[openspec:lh-bench#Export stays inside the arm closure]]

The recording is keyed per `lh_export` run, because Lean elaborates theorem bodies in parallel. Definitions outside the template's import closure are inlined as `def lhx_k`. Constructors and theorems outside the closure, and forbidden constants of `arms/<arm>.json`, are refused with the rule that introduced them. The region is re-elaborated in a fresh `lean` process, and its `#print axioms` may list only `propext`, `Classical.choice` and `Quot.sound`. Failures point to `docs/lh/export.md`. Decisions: [[decisions#Export prints scripts with explicit intermediate assertions]], [[decisions#M5 scenarios amended to the built benchmark]].

## Grading

`bench/grader.py` runs LHL's grader natively and unconfined, with the comparator in `.lake/comparator`.

- defines:: [[openspec:lh-bench#Splicing and grading through LHL's grader]]
- defines:: [[openspec:lh-bench#Attempt records in LHL's schema]]

Attempts are written in LHL's `lhl-attempt/1` schema. The `lh` arm proves with `lh_hoare` and is graded in LHL's `hoare` arm, so it copies the hoare grade (`graded_in: hoare`). A container script exists (`bench/container.sh`), but the image is not built. Decisions: [[decisions#Grading runs LHL's grader unchanged]], [[decisions#The lh arm is graded in the Hoare arm]].

## No-LLM evaluation

The 61 positive Textbook tasks run with their committed certificate and λHoare's default automation in four arms: `wp`, `hoare`, `vcgen` and `lh`.

- defines:: [[openspec:lh-bench#Deterministic evaluation without an LLM]]
- defines:: [[openspec:lh-bench#Intermediate assertion inference measure]]
- defines:: [[openspec:lh-bench#One command per evaluation part]]

Certificates live in `certs/textbook/`. `bench/extract_certs.py` extracted 53 of them from Meta's VCGen references, dropping cuts. 5 are written by hand from the WP references, and 3 benches have none (`certs/textbook/INDEX.json`). Results are cached per task under a stamp of the pin, the certificate, the driver and λHoare's sources. `M5-unif.json` counts the `seq_bw`, `ite_bw` and `while_bw` nodes of every exported `lh_hoare` proof and the `R` assertions found by unification. Certificates hold no cut, so `candidate` is always 0. `bench/unif_probes.json` adds a residual tactic for benches whose arithmetic the default closers miss (`factorial`), only to count their nodes. A probe is never an attempt.

## LLM evaluation

The adapter, the check command, the queue and the token accounting are built and tested against a fake `claude`, but the evaluation is not run.

- defines:: [[openspec:lh-bench#LLM evaluation is gated on a license decision]]
- defines:: [[openspec:lh-bench#Headless Claude Code adapter]]
- defines:: [[openspec:lh-bench#Token accounting from the CLI]]
- defines:: [[openspec:lh-bench#Check command with a fixed budget]]
- defines:: [[openspec:lh-bench#Throttled queue within Pro limits]]
- defines:: [[openspec:lh-bench#Scope statement in the README]]

`bench/run_lhl_tasks.py llm` refuses to start until [[decisions#LHL's license limits P1 to the no-LLM evaluation]] is superseded by one stating `llm_evaluation: permitted`. When run, it would use headless Claude Code on the owner's Pro plan ([[constraints#No paid API budget]]), one Sonnet model, one sample, 25 checks per task, and a queue that pauses on rate limits.
