# λHoare — agent rules

Read HANDOVER.md (v2) first: it is the plan of record. Then run `tg ontology` and read
tg.md/decisions.md and tg.md/constraints.md. Work milestone by milestone (HANDOVER §8), one
openspec change at a time, and follow openspec/config.yaml (it holds the Lean, ELPI and Rust
practices).

## Hard rules
- Track A: never modify or copy LHL's Core.lean as trusted code. LHL @1cd8c69 is the semantics of record.
- Track B: the Lean file exported from the LLBC LF signature, plus rust/LambdaHoareRust/Statement.lean, is the trusted semantics; change it
  only through a reviewed openspec change, never to make a proof pass.
- ELPI, the Charon translator and the proof layers are untrusted. Every result is a Lean theorem
  checked by the kernel; statements mention only LHL.* (or the exported LLBC definitions) and the
  program/spec under test.
- A proof for an LHL method is a term of that method's judgment and avoids the constants it forbids
  in LHL's arms/*.json.
- Allowed axioms: propext, Classical.choice, Quot.sound. No sorry/admit/native_decide/new axioms.
  Add every theorem to tests/Axioms.lean. Rust std contracts are hypotheses, never axioms.
- Never weaken or change a spec to make a proof pass. Ask the human.
- "Not refuted" ≠ "correct". A Rust theorem is about the program under our semantics,
  conformance-tested against rustc and Miri. Say so in every report.
- On disagreement with LHL Interp, rustc or Miri, the reference wins: fix the clauses, add a regression test.
- No paid API calls. LLM experiments run only through headless Claude Code on the owner's Pro plan.

## Conventions
- Lean namespaces LambdaHoare / LambdaHoare.Rust; ELPI predicates lh. / lh.rs.; files
  elpi/lh_*.elpi and rust/elpi/lh_rs_*.elpi; never `lhoare` or `LHL*` in public names.
- One ELPI clause per semantic or proof rule, headed `% <Judgment>.<ctor> — <File>.lean:L<n>`.
- Certificates are LHL `Annots` values in certs/*.lean.
- Record decisions in tg.md/decisions.md; annotate code with `@tg: implements:: [[…]]` and tests
  with `@tg: verifies:: [[…]]` (`--` Lean, `%` ELPI, `//` Rust).

## Before finishing any task
- lake build && lake test (and in rust/: cargo fmt --check, cargo clippy -- -D warnings, cargo test)
- python3 scripts/check-mirror.py (from M1 on)
- openspec validate --all --strict
- tg check && tg ontology check
- update CHANGELOG.md, the current change's tasks.md, and its section in tg.md/changes.md

%% tg:begin %%
# Before starting work

- Run `tg search` to find sections relevant to your task. Read them with `tg section` to understand the design intent before writing code.
- Run `tg expand` on user prompts to expand any `[[refs]]` — this resolves section names to file locations and provides context.
- Run `tg ontology` once per session to learn this project's types and edge types. Use those names; never invent a synonym for a relation the ontology already has.

# Post-task checklist (REQUIRED — do not skip)

After EVERY task, before responding to the user:

- [ ] Update `tg.md/` if you added or changed any functionality, architecture, decisions, tests, or behavior — as typed sections with typed edges (see below), not only prose
- [ ] Run `tg check` — all wiki links, code refs and annotations must pass
- [ ] Run `tg ontology check` — every typed edge you wrote must use a declared edge type with allowed endpoints and properties
- [ ] Do not skip these steps. Do not consider your task done until all three pass.

---

# What is lat.md?

This project keeps its intent — architecture, decisions, constraints, requirements and test specs — in the `tg.md/` directory as a **typed graph**: cross-linked markdown sections whose files have types (`Decision`, `Requirement`, `Constraint`, ...) and whose links have names (`motivated_by`, `constrains`, `implements`, ...) and properties (`since`, `ticket`, `confidence`). The `tg` CLI (Typed Graph) reads, checks and queries it, and is compatible with the lat.md format. Use it to ground your work in the actual architecture rather than guessing, and to answer questions with a query instead of a grep.

# Commands

```bash
tg search "natural language"  # find sections (lexical; hybrid with embeddings)
tg section "file#Section"     # read a section with its links and code references
tg locate "Section Name"      # find a section by name (exact, fuzzy)
tg refs "file#Section"        # what references a section
tg expand "user prompt text"  # expand [[refs]] to resolved locations
tg ontology                   # the project's types, edge types, endpoints and edge properties (from Types/)
tg ontology check             # typed edges in docs and code that the ontology does not allow
tg cypher "MATCH (d:Decision)-[r:motivated_by]->(c) RETURN d.title, c.title, r.since"   # query docs and code
tg edges --type implements    # typed edges written from code
tg check                      # validate links, code refs, indexes and annotations
tg migrate --dry-run          # from plain lat.md: type files, turn links into typed edges (see the tg-migrate skill)
```

Run `tg --help` when in doubt about available commands or options.

# The ontology

`Types/` holds the project's ontology as schema notes; `tg ontology` prints it, `tg.md/code-ontology.md` explains how to use it. The bundled code ontology has six types — **Decision**, **Requirement**, **Scenario**, **Constraint**, **Concept**, **Change** — and edge types such as `implements`, `verifies`, `-contradicts`, `supersedes`, `motivated_by`, `constrains`, `refines`, `depends_on`, `defines`, `changed_by`. A project may add its own types and edges to `Types/`: check `tg ontology` rather than assuming the list above, and use a domain type wherever it fits better than a generic one.

- **Type every file of intent.** Put `type:` in the frontmatter: `type: Decision` for `decisions.md`, `type: [Requirement, Scenario]` for a mixed file. Every section below the title gets that label in queries.
- **Name every relation.** When a section relates to another section, a requirement or code, write the relation as a typed edge line, not only as prose.
- **Put facts about a relation on the edge**: `{since: "2.3"}`, `{ticket: "PLAT-481", until: "2026-Q4"}`, `{confidence: partial}`, `{strength: must}`. `tg ontology` lists the properties each edge type takes.
- **The minus sign means disagreement** and nothing else: `-contradicts::` marks something knowingly in conflict.
- **A relation the ontology lacks** is a schema change: add the edge type to `Types/` (with `from`, `to`, properties and a `description`) instead of inventing a one-off name, then use it.
- **Mark a part only when something points at it.** A section may hold the XML elements its type declares (`tg ontology` lists them with what they mean), such as `<option id="redis" outcome="rejected">` in a Decision or `<rule id="lockout">` in a Requirement, with blank lines inside. An `id` makes it addressable as `[[file#^id]]` and a typed edge line inside it starts at the element; leave everything else as prose.

# Writing typed docs

A section keeps its leading paragraph first; typed edge lines follow as a list. Each line is an ordinary `[[wiki link]]` for `tg check`, and a named edge with properties in the graph:

```markdown
---
type: Decision
---
# Decisions

Choices we made, with their reasons and the alternatives we rejected.

## Short-lived access tokens

Access tokens expire after 15 minutes and refresh tokens rotate on every use.

- motivated_by:: [[constraints#Session limit]] {weight: primary, since: "2.3"}
- supersedes:: [[decisions#Long-lived sessions]] {reason: "audit finding"}
- -contradicts:: [[decisions#Stateless gateway]] {ticket: "PLAT-481", until: "2026-Q4"}

The refresh endpoint keeps a small revocation list, which is why the gateway is no longer fully stateless.
```

Edges can point at sections (`[[file#Section]]`), at spec requirements and scenarios (OpenSpec, e.g. `[[openspec:<capability>#<Requirement>]]`) and at code (`[[src/auth/token.ts#refresh]]`).

# Syntax primer

- **Section ids**: `tg.md/path/to/file#Heading#SubHeading` — full form uses the project-root-relative path. Short form uses the bare file name when unique (e.g. `search#RAG Replay Tests`).
- **Wiki links**: `[[target]]` or `[[target|alias]]` — cross-references between sections. Can also reference source code: `[[src/foo.ts#myFunction]]`, `[[src/server.ts#App#listen]]` (class method).
- **Typed doc edges**: `- type:: [[target]] {key: value}` on its own line in a section — a named edge from that section; `-type::` makes it negative.
- **Element ids**: `[[decisions#^redis]]` reaches the element with `id="redis"` in that file; in spec files `[[adr:0003#^redis]]` or `[[openspec:auth#^lockout]]`.
- **Typed code edges**: `// @tg: implements:: [[decisions#Short-lived access tokens]] {since: "2.3"}` — a named edge from the next declaration; a bare `// @tg: [[x]]` or `// @lat: [[x]]` is a plain link.
- **Spec requirements** — `tg trace --gaps` shows what is unimplemented or unverified across every spec framework the project uses:
- **OpenSpec** (`openspec/specs/<capability>/spec.md`): point code at the requirement it realizes with `// @tg: implements:: [[openspec:<capability>#<Requirement>]]` and tests at the scenario they prove with `// @tg: verifies:: [[openspec:<capability>#<Requirement>#<Scenario>]]` directly above the `it(`. List what a lat.md file explains as `openspec: [<capability>]` in its frontmatter.

# Questions to ask the graph

Use `tg cypher` (or the `tg_cypher` MCP tool) before reading files one by one; add `--code annotated` to include code:

```cypher
// Why does this decision exist?
MATCH (d:Decision {title: "Short-lived access tokens"})-[r]->(x) RETURN type(r), x.title, r
// Requirements nothing implements
MATCH (q:Requirement) OPTIONAL MATCH (c)-[i:implements]->(q) WITH q, count(i) AS n WHERE n = 0 RETURN q.title
// Known debt, with its ticket and deadline
MATCH (a)-[r:contradicts]->(b) RETURN a.title, b.title, r.ticket, r.until
```

# Test specs

Key tests can be described as sections in `tg.md/` files (e.g. `tests.md`, typed `Scenario`). Add frontmatter to require that every leaf section is referenced by an `@lat:` or `@tg:` comment in test code:

```markdown
---
type: Scenario
lat:
  require-code-mention: true
---
# Tests

## User login

Verify credential validation and error handling for the login endpoint.

### Rejects expired tokens
Tokens past their expiry timestamp are rejected with 401, even if otherwise valid.

- refines:: [[requirements#Token expiry]]
```

Each test references its spec with exactly one comment next to the test:

```python
# @lat: [[tests#User login#Rejects expired tokens]]
def test_rejects_expired_tokens():
    ...
```

`tg check` flags any spec section not covered by a code reference, and any reference to a nonexistent section.

# Section structure

Every section in `tg.md/` **must** have a leading paragraph — at least one sentence right after the heading, before any child heading or edge list. The first paragraph must be ≤250 characters (excluding `[[wiki link]]` content). It is the section's overview and is used in search results and command output.
%% tg:end %%
