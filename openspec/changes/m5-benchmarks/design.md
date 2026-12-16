## Context

By M4, λHoare proves programs inside its own Lean environment: `theorem x_ok : LHL.Hoare.ProgramProvable S P := by lh_hoare cert:=x.cert`, with `import LambdaHoare`. Meta's grader accepts none of that directly. A task (LHL `docs/PROTOCOL.md` §2) is a committed template whose imports are fixed (for the hoare arm `import LHL.Hoare.HoareHelpers` plus the program module, e.g. `tasks/textbook/hoare/arrayMaxA.lean`); only the region between `-- !task @start` and `-- !task @end` is submitted, spliced, elaborated once by `lhl-elab` (`grade/LhlElab.lean`) and checked by `lhl-check` (`grade/LhlCheck.lean`, checks C1–C7: imports, one offered theorem, kernel replay, statement equality, axioms ⊆ {propext, Classical.choice, Quot.sound}, clean declarations, layer). C7 walks every constant the theorem reaches through the task module and rejects any `LHL` constant outside the arm's closure; for `_ok` it also forbids `arms/<arm>.json` `proof_forbidden_constants` (all of `LHL.BigStep.*`, `LHL.Safe`, `LHL.ExactContracts` in hoare, wp and vcgen).

So M5 has two jobs: get λHoare's proofs into that format (export), and run two evaluations through Meta's grader. Facts from the pinned clone that shape it:

- `tasks/manifest.jsonl` has 84 textbook benches per arm (336 lines); `refs/textbook/expected.json` marks 61 `ok` and 23 `not_ok`. HANDOVER's "Textbook-83, 60 positive" predates the pin; this change uses the 61.
- `refs/textbook/vcgen/*.lean` (54 proofs) state `MainVC program A spec invs` (`LHL/Vcgen/Vcgen.lean:600`) with `A : Annots` and `invs : List Inv` written out, e.g. `arraySum_vc : MainVC program [] spec [arraySum_inv]`: an extractable certificate. `refs/textbook/wp/*.lean` (9 proofs) give invariants as `.whileInv (fun τ => …)` arguments, extracted by hand. `RESULTS.tsv` beside them gives Meta's `heartbeats` and `lines` per reference.
- `runner/lhlrun` speaks HTTP wires only (`docs/HARNESS.md`: `/v1/responses`, `/v1/messages`), needs `bwrap` (Linux), records `lhl-attempt/1` lines, and has a one-submission CLI `python -m lhlrun check <task> <file>` (`runner/lhlrun/cli.py:192`).

## Goals / Non-Goals

**Goals:** export within each arm's scope; one driver for splicing and grading; a reproducible no-LLM table; an LLM comparison where only the method differs; records in Meta's schema; one command per part.

**Non-Goals:** reproducing Meta's absolute pass rates (different harness, stated in the README); negatives and opsem in the LLM run; SVD/CLIB LLM runs; any change to LHL's grader or templates.

## Decisions

### D-M5-1 Export prints scripts with explicit intermediate assertions (new)

`lh_export` prints the proof as a `by` block of `refine` steps, one per proof-layer node, each naming its constructor with every intermediate assertion written out (`(R := fun σ => …)`), and each residual goal followed by the tactic that closed it in λHoare (`omega`, `simp only […]`, `wp_eval_omega`, …). It then re-elaborates the text in a scratch file whose header is the template's header and fails if elaboration differs.

- Rejected: printing the raw term with `pp.all` — round-trips, but is unreadable, huge on `rfl` evaluation facts, and breaks on auxiliary `match`/structure-eta terms. Rejected: `#print`-ing the theorem and splicing `exact` of a compiled constant — the region cannot import `LambdaHoare`. Rejected: shipping our tactic inside the region via `elpi_tactic` — needs `import Elpi`, which the frozen header forbids (C1).
- motivated_by [[constraints#Results stay comparable with Meta's]]; motivated_by [[decisions#Two layers in ELPI over the LHL kernel]] (ELPI builds the derivation; export only prints it).

### D-M5-2 The lh arm is graded in the Hoare arm (new)

An `lh` attempt submits a certificate (`Annots`); its `check` runs `lh_hoare`, exports, and grades against `tasks/textbook/hoare/<bench>.lean` (`_ok : LHL.Hoare.ProgramProvable spec program`, `LHL/Hoare/Hoare.lean:157`).

- Rejected: grade in the vcgen arm — the lh agent then differs from Meta's VCGen agent only in who proves the VCs, and the paper's thesis (unification finds HoareP's `R`) is not exercised. Rejected: best of hoare/wp/vcgen per task — cherry-picking inflates `lh`.
- motivated_by [[decisions#Certificates are LHL Annots in Lean files]]; motivated_by [[glossary#Intermediate assertion]].

### D-M5-3 Grading runs in LHL's container image (new)

`bwrap` is Linux-only and the owner's machine is macOS. `check` and the final grade run `python -m lhlrun check|grade` inside the image built from `runner/Containerfile`, with the λHoare-exported region as input; Claude Code runs on the host.

- Rejected: re-implementing the sandbox — would no longer be Meta's grader. Rejected: running Claude Code inside the container — the Pro login lives on the host.
- motivated_by [[constraints#Results stay comparable with Meta's]].

### D-M5-4 One adapter for every method (realizes an existing decision)

Realizes [[decisions#LLM runs inside a Pro subscription]] and [[decisions#P1 evaluates both without and with an LLM]] (constrained by [[constraints#No paid API budget]]). What the adapter replicates from `runner/lhlrun`: the private workspace (`Task.lean` plus the template's import-closure sources and the arm's workspace examples, `harness.py`), the three-block system prompt (shared rules, the arm block read from `docs/arms/<arm>.md`, the mode with budget `k`, `prompts.py`), feedback shaping (`feedback.py`: errors first, 6000 characters per message, 40 000 per check), limits (900 s wall, 120 s per Lean run, 120 turns, k = 25, 3 GB) and stops (`submitted`, `checker_budget`, `max_turns`, `timeout`, `rate_limit` excluded from denominators). The `lh` arm adds one prompt block, `bench/agent/prompt/lh.md`, built the same way.

- Rejected alternatives are recorded in the decision (`lhlrun` on the paid API; API credits).

### Constraints that bind this design

- [[constraints#Results stay comparable with Meta's]] binds export (scope, forbidden constants) and grading (Meta's grader, unchanged).
- [[constraints#No paid API budget]] binds the adapter and queue.
- [[constraints#LHL is the only trusted semantics]] binds every record: only `lhl-check` produces `pass`.
- New constraint to record: *Pro plan usage limits* — source: Anthropic's Pro plan terms; binds the queue's rate (constrains D-M5-4).

## Pipeline

```mermaid
sequenceDiagram
  participant Q as queue.py
  participant CC as claude -p (host)
  participant CK as check (host script)
  participant LH as lake env lean + lh_hoare (host)
  participant EX as lh_export
  participant G as lhlrun check / grade (container)
  Q->>CC: task folder, prompt, --allowedTools, --output-format json
  loop at most 25 checks
    CC->>CK: ./check
    alt arm = lh
      CK->>LH: elaborate Cert.lean (Annots)
      LH->>EX: built proof
      EX-->>CK: region text, re-elaborated under template header
    else arm = wp | hoare | vcgen
      CK->>CK: region of Task.lean as written
    end
    CK->>G: splice into committed template, lhl-elab, lhl-check
    G-->>CK: verdict.json, elab.json
    CK-->>CC: shaped feedback (rule, goal, certificate entry, doc)
  end
  CC-->>Q: result JSON (usage, num_turns, duration_ms)
  Q->>G: final grade (lhl-check AND comparator)
  Q->>Q: append lhl-attempt/1 record
```

## ELPI side and Lean side

ELPI computes the derivation and records, per node, the constructor and its instantiated implicit arguments; Lean (`Export.lean`) prints them; the grader's kernel replay (C3) is the only judge. Representative clause, `HoareP.seq` (`LHL/Hoare/Hoare.lean:124`, constructor `seq {c₁ c₂ : Cmd} {P R : Assn} {Q : Exit → Prop}`), as M3 writes it with M5's export trace added:

```elpi
% HoareP.seq — Hoare/Hoare.lean:L124
lh.hoare F G P (seq C1 C2) Q
    {{ @LHL.Hoare.HoareP.seq lp:F lp:G lp:C1 lp:C2 lp:P lp:R lp:Q lp:D1 lp:D2 }} :-
  lh.hoare F G P C1 {{ LHL.Hoare.SeqPost lp:R lp:Q }} D1,   % R: a unification variable
  lh.hoare F G R C2 Q D2,
  lh.export.node "LHL.Hoare.HoareP.seq" [pr "R" R].
```

For `arrayMaxB` the printed region step is (the λ-term is what unification found for `R`):

```lean
refine LHL.Hoare.HoareP.seq (R := fun σ => σ = σ₀.updLocal "i" 1 ∧ …) ?_ ?_
```

and the region opens with the statement's own reduction, `refine ⟨Γ, hΓ, _, rfl, fun σ₀ hentry hpre => ?_⟩` against `LHL.Hoare.ProgramProvable` (`Hoare.lean:157`), with `Γ := specContracts …` and `hΓ` from `specContracts_valid` (`LHL/Hoare/HoareHelpers.lean:841`) when the program has callees.

## Agent-facing design

- **LLM writes:** in the `lh` arm, one file `Cert.lean` holding `def cert : LHL.Vcgen.Annots` (and optionally `candidates`); in Meta's arms, the region of `Task.lean`, as in `lhlrun`.
- **Mechanical:** export, splicing, grading, budget counting, records.
- **Structured `check` output** (JSON, then the shaped text Meta's feedback gives):
  `{"verdict","reason","checks":{C1..C7},"lh":{"rule":"HoareP.whileDo","goal":"⊢ …","cert_entry":"main.invs[0]","doc":"docs/lh/hoare.md#whileDo"},"checks_left":N}`. Lean errors from the region keep Meta's shaping; `lh` errors name the failing rule, the goal, the certificate entry and a doc pointer.
- Each generated scratch file (`Cert.lean` elaboration, export round-trip) is one small file checked with `lake env lean` in seconds.

## Risks / Trade-offs

| Risk | Mitigation |
|---|---|
| Exported text does not re-elaborate (pretty-printer loss) | Explicit `(R := …)` arguments, `pp.fieldNotation false`, `pp.proofs true` for printed λ-terms; round-trip check before grading; failing tasks listed in `M5-export.json` with the first diverging node |
| Export pulls a constant outside the closure (e.g. a `LambdaHoare` lemma, or `wp_eval_omega` in the hoare arm) | Export resolves every constant against the arm's closure (computed from the scope module's header, as `lhl-check` does) and inlines λHoare lemmas into the region; `tests/Export.lean` covers each arm |
| Pro usage limits stall the run | Queue at a few tasks a day, back off on a usage-limit result, record `rate_limit` (excluded), resume from the queue file |
| Claude Code tool restrictions leak (e.g. reading `refs/`) | Run in a fresh copy of the task folder as cwd; `--allowedTools "Read Write Edit Bash(./check)"`, `--disallowedTools` for web and agent tools; `refs/` and the clone are not under the folder; record the CLI version |
| `claude -p` usage fields change | Parse defensively; store the raw `usage` object beside the mapped `tokens` |
| Model alias drifts mid-run | Record the model id the CLI reports per attempt; abort the queue if it changes |
| Container grading slow on macOS | Warm `.lake` build inside the image once; measure `grade_s` |

## Measurements (bench/results/)

- `M5-nollm.json`: per arm and bench — solved, certificate size (characters and tokens of `Cert.lean`) against Meta's reference region (`lines`, characters), `heartbeats.total` and `max_decl` from `elab.json`, export round-trip time.
- `M5-unif.json`: per `lh_hoare` proof — count of `seq`, `ite`, `whileDo` nodes, how many intermediate assertions came from unification and how many from candidates.
- `M5-llm/attempts.jsonl` (`lhl-attempt/1`, `adapter: "claude-code-headless"`) and `M5-llm/summary.json`: pass@1, checker calls, tokens, `wall_s`, `model_s` (from `duration_api_ms`), `lean_s`, `rate_limit` count.
- `M5-export.json`: export failures by first diverging node.
