## ADDED Requirements

### Requirement: Integer constants
A read of a `const` whose initializer is one integer literal SHALL be translated to that literal. A `static`, a constant whose initializer computes, and a constant of any other type SHALL be refused as `PlaceKind::Global`. The trusted signature SHALL NOT change.

#### Scenario: An integer constant becomes its literal
- **WHEN** `cargo lh translate` meets `x % LIMIT` with `const LIMIT: u32 = 65521`
- **THEN** the image holds the `u32` literal 65521 as the operand

#### Scenario: Statics and computed constants are refused
- **WHEN** a function reads `static START: u32 = 7`, or `const TWICE: u32 = LIMIT * 2`
- **THEN** the report names `PlaceKind::Global` with the function, and no image is written for it
