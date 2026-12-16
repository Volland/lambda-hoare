---
type: Concept
openspec: [lh-workspace]
---
# Overview

λHoare is Hoare logic as λProlog clauses running in Lean through lean-elpi: run a program, search for counterexamples, build proofs. The Lean kernel checks every result.

## Mission

λHoare restates Meta's Leanified Hoare Logic (LHL) as clauses, so one relational definition runs programs, finds kernel-checked refutations and builds proof terms for LHL's four methods.

The same machinery then verifies safe Rust through a semantics written as an LF signature. The plan of record is `HANDOVER.md`; the choices behind it are in [[decisions]].

## Main ideas

The thesis: λProlog earns its place in the proof logic, where assertions are λ-terms and intermediate assertions are unification variables, not in LHL's program syntax.

- Binders live in LHL's proof rules: `∀σ`, `∀v` and `∀ex` premises become `pi` goals, contracts become `=>` hypotheses, and WpD.seq's `M` and HoareP.seq's `R` are solved by pattern unification. See [[glossary#Intermediate assertion]].
- ELPI builds proof terms; Lean only checks them. See [[decisions#Two layers in ELPI over the LHL kernel]].
- Certificates are data: LHL's own `Annots`. See [[decisions#Certificates are LHL Annots in Lean files]].
- For Rust, the LF layer gives one checked signature whose ELPI derivations become kernel-checked certificates; binders serve symbolic values in proofs. See [[decisions#Rust semantics as an LF signature on LLBC]].

## Tracks

Two tracks share the ELPI proof machinery: Track A on LHL, comparable with Meta's results, and Track B on safe Rust. See [[decisions#Two tracks and two papers]].

Track A: M0 spikes, M1 execution layer, M2 refutations, M3 proof layer (WP and Hoare), M4 VCGen and opsem, M5 benchmarks, M6 concurrency. Track B: R1 LLBC semantics, R2 translator and contracts, R3 proof rules, R4 std contracts and case studies. The work items are listed in [[changes]].

## Trust

Track A trusts only LHL's `Core.lean` and the Lean kernel; Track B trusts the exported LLBC signature and the kernel. See [[constraints]].

## Workspace and spike records

The root Lake package `lambda-hoare` pins LHL by commit and lean-elpi by tag on Lean 4.35.0; `rust/` is a second Lake package and a Cargo workspace. See [[decisions#Workspace pins confirmed by S1]].

Spikes live in `spikes/` (Track A) and `rust/spikes/` (Track B), outside the `LambdaHoare` library. `#measure` (`spikes/Common/Measure.lean`) prints one JSON line per measured command; `scripts/spike-result.py` turns those lines into `bench/results/S<n>.json`, and each spike's answer is a section of [[decisions]]. `scripts/check-results.py` and `scripts/check-pins.py` keep both honest.

