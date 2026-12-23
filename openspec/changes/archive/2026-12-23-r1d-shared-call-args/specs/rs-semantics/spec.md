## ADDED Requirements

### Requirement: Argument views of opaque calls
The argument views an opaque call's event is matched against SHALL be, for a top-level shared-borrow argument, the value it points to with loans stripped, and for any other argument the argument itself. A shared borrow whose value cannot be read SHALL be a fault of the call, not `o_env`.

#### Scenario: A shared argument shows its value
- **WHEN** the image of `fn e(v: &Vec<u32>) -> bool { v.is_empty() }` runs on a borrow of `v_array [1]` with the trace `[ev vec_is_empty [v_array [1]] (v_bool false) []]`
- **THEN** it returns `v_bool false`
- **AND** with an event whose argument is `v_array []` the outcome is `o_env`
