# Architecture

How λHoare's layers are built, one file per layer.

- [[execution-layer]] — the ELPI mirror of LHL's evaluation and `run`, `#lh_run`, reification and the mirror checks (M1)
- [[refutations]] — `lh_refute`: the counterexample search, the proof term, witness tiers and failure reports (M2)
- [[wp-rules]] — the `WpD` constructors and `WPHelpers` lemmas the WP clauses emit, with their clauses (M3)
- [[hoare-rules]] — the `HoareP` constructors and `HoareHelpers` backward rules the Hoare clauses emit, with their clauses (M3)
- [[vcgen-rules]] — the `annotAux`, `vcj` and `rel` equations of LHL's VCGen with their clauses, and the markers the conditions keep (M4)
- [[opsem-rules]] — the `BigStep` constructors `safe_of` inverts, the opsem contracts and evaluation equations (M4)
- [[benchmarks]] — `lh_export`, grading through LHL's grader, the no-LLM evaluation and the gated LLM harness (M5)
- [[concurrency]] — the `CStep` mirror, `#lh_conc_run`, the bounded interleaving search and `lh_conc_refute` (M6)
- [[rust-semantics]] — the LLBC signature, its export, the statement file, `#lh_rs_run` and conformance (R1)
- [[rust-translator]] — `cargo lh`, the ELPI translator, refusals, generated images and contracts (R2)
- [[rust-proof]] — `Wp` over LLBC, the ELPI planner, `lh_rs_wp`, certificates and their search (R3)
- [[rust-std]] — the assumed `std` contracts, their path map and conformance, and the crate case studies (R4)
