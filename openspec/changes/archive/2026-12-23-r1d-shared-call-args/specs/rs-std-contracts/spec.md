## ADDED Requirements

### Requirement: Contracts on shared references
The contract library SHALL cover `Vec::len`, `Vec::is_empty`, `Option::is_some`, `Option::is_none`, `Result::is_ok` and `Result::is_err`, each stating its result from the value behind the `&` argument, with the same `_sat`, `check`, `check_iff`, path clause and conformance test as the other contracts.

#### Scenario: is_some in a proof
- **WHEN** `lh_rs_wp` is run on `fn has(o: &Option<u32>) -> bool { o.is_some() }` with a contract that the result is `true` exactly for `Some _`, and `ext` built by `std_ext%`
- **THEN** the theorem is accepted, and `#print axioms` lists at most `propext`, `Classical.choice` and `Quot.sound`

#### Scenario: Events of Vec::len pass
- **WHEN** `scripts/run-std-conformance.py` records `Vec::<u32>::len` on 200 seeded vectors, natively and under Miri
- **THEN** every event satisfies `Std.Vec.len.check`, and an event with the length changed by one does not
