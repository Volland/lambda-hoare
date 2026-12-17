---
type: Constraint
---
# Constraints

Rules that bind every decision and every line of λHoare code, whatever milestone is in progress.

## LHL is the only trusted semantics

In the LHL part of λHoare, LHL's `Core.lean` at the pinned commit is the semantics of record. That part adds no trusted code: ELPI is an untrusted proof producer and every result is a Lean theorem over `LHL.*`.

For concurrency (M6) the trusted base also includes `concurrency/LHLConc/Syntax.lean` and `Semantics.lean`, which LHL itself marks TRUSTED; M6 results are theorems over `LHLConc.*`.

The Rust sub-module has its own trusted base: see [[constraints#Rust semantics is the exported signature]].

`#print axioms` on every accepted theorem shows only `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, `admit`, `native_decide` or new `axiom`.

- constrains:: [[decisions#Two layers in ELPI over the LHL kernel]] {strength: must, source: "HANDOVER §1"}

## Results stay comparable with Meta's

A positive proof for a method must be a term of that method's own judgment (`WpD`, `HoareP`, VCGen conditions, `Holds`), and must not use the constants that arm forbids in `arms/*.json`.

This is what lets λHoare report numbers next to the LHL paper's on Textbook-83, SVD-100 and CLIB-106.

- constrains:: [[decisions#Two layers in ELPI over the LHL kernel]] {strength: must, source: "LHL docs/PROTOCOL.md, arms/*.json"}

## Rust semantics is the exported signature

For the Rust sub-module, the trusted base is the Lean file exported from the LLBC LF signature, a small hand-written statement file (`Safe`, `Contract`, `FnHolds`), and the Lean kernel. Both are reviewed like LHL's `Core.lean`.

ELPI search, the Charon translator and the Rust proof rules stay untrusted: each Rust result is a Lean theorem over the exported definitions.

- constrains:: [[decisions#Rust semantics as an LF signature on LLBC]] {strength: must}

## No paid API budget

The project has no money for API calls. Anything that uses an LLM must run inside the owner's Claude Pro subscription, within its usage limits.

- constrains:: [[decisions#LLM runs inside a Pro subscription]] {strength: must}

## Benchmark refutations see only Core and Interp.Sound

Inside a benchmark task file, a refutation may use only `LHL.Core` and `LHL.Interp.Sound`: every arm's scope imports `LHL.Interp.Sound` and none imports `LHL.Interp.Entry`.

So `mkEntry` and `not_holds_of_runMain` are not available there; the entry state's `IsEntryState` proof is built directly, as `LHL/Examples/WP.lean:374` does.

- constrains:: [[decisions#Refutations by kernel decide confirmed by S3]] {strength: must, source: "LHL docs/arms/*.md, LHL/WP/WPHelpers.lean:92"}
- constrains:: [[decisions#Refutation terms with an explicit entry state]] {strength: must, source: "LHL docs/arms/*.md"}

## Pro plan usage limits

LLM runs share the owner's Claude Pro plan, whose usage limits reset on a rolling window; a run that hits them must pause, not fail, and must never move to paid API usage.

- constrains:: [[decisions#LLM runs inside a Pro subscription]] {strength: must, source: "Anthropic Pro plan terms"}

The queue (`bench/agent/queue.py`) runs a few attempts a day, records a usage-limit stop as `rate_limit` (excluded from denominators) and requeues the attempt.

## Conformance runs with overflow checks

Examples compared against the semantics are built with `overflow-checks = true`, so that MIR carries `BinOp::Add(OverflowMode::Panic)` and the overflow `Assert` the signature turns into a fault (D-R1.6).

- constrains:: [[openspec:rs-conformance#Differential conformance against rustc and Miri]] {strength: must}

Source: rustc's `-C overflow-checks`. Applied in `rust/examples/s5/Cargo.toml`.

