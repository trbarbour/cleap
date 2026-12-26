# Step REP58 (December 2026): 57 is the least number of tests for four shared fields

Brief `doc/TASK-LEAN-AFTER-754.md`, REP58. Report `doc/reports/REPORT-REP58.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Hits`, `mem_requirements`, `drop_some`, `sees_iff` (tests) | brief: explicit translations of the two predicates; Q22 | definition; theorems, for any number of fields |
| `hits_meets`, `meets_iff` (tests) | brief: join REP47's necessity to REP46's sufficiency | theorems, for any number of fields; `Fresh` is needed in one direction only |
| `decides_iff`, `decides_iff_meets` (tests) | brief: the exact equivalence on the same order universe | theorems, for the 168 orders in every nesting |
| `minimum` (tests) | brief: the minimum 57 | theorem: 57 orders that decide, and no fewer |
| `canon`, `decides_canon`, `decides_iff_any`, `other_order` (tests) | brief: orders outside the universe | theorems; an example that decides and has no order of one group as it stands |
| `repeated`, `without_single`, `twice` (tests) | brief: repeated orders and a missing singleton | theorems; an example where the two conditions differ |
| `spare`, `full_decides`, `forced_iff`, `forced_count` (tests) | brief: are the 20 forced orders all of them? | theorems: yes, and the family without any other one decides |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP58.txt` |
