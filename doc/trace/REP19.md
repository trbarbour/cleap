# Step REP19 (December 2026): can the order of a finished branch's log change its solver label?

Brief `doc/TASK-LEAN-PARALLEL-501.md`, "REP19" (PR 526). Report `doc/reports/REPORT-REP19.md`. Started from the round's baseline `fc304421`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `label`, `store`, `label_eq` | brief, part 1 (how the real solver builds columns and rows) | the definitions, on `leafLabel` and `exactStore`; report, section 2 |
| `log`, `same`, `related` (tests) | brief, part 1 (equal maps, the same atoms by key, another order) | the theorems |
| `moved`, `replay`, `replay_checked` | brief, part 1 (agreement of joint models; transport of a point) and part 3 (replay against both logs) | the theorems; `replayed`, `not_by_position` |
| `order_matters` (tests) | brief, part 2 (equal limits: zero, the first success and one unit less) and part 3 (a counterexample) | the theorem; `search_sees` for the whole search |
| `spent`, `other_point` (tests) | brief, part 2 (cost, chosen witness and label kept apart) | the example after `spent`; `other_point` |
| `rows`, `label_rows` | brief, part 2 (row order) | the theorems |
| `linked_apart`, `dropped_or_not`, `direction` (tests) | brief, part 2 (alias orientation separately) | the theorems; `search_drops` |
| `Crossing`, `dropped_iff`, `label_dropped` | brief, part 3 (invariance on an actual solver path) | the theorems, on `refSolverC intervalCloser` |
| `Renames`, `single_of_dot`, `SameAtoms.store`, `SameAtoms.dropped` | brief, part 3 | the theorems |
| `InBox`, `found_settled`, `SameAtoms.found`, `enough` | brief, part 3 | the theorems; `settled` |
| `clash`, `cycle`, `loop`, `unused`, `twice` (tests) | brief, part 3 (contradictory logs, a cycle, unused variables, duplicate keys) | `contradiction`, `cycle_unresolved`, `unused`, `repeated_key` |
| `Small`, `inBox_iff`, `found_same`, `never_opposed` | brief, part 4 (the weakest relation for a client) | the theorems; report, section 5 |
| No change of the search, print order or store | brief, part 4 | no library module in the diff |
| Axioms `propext`, `Quot.sound` at most | L13 | `#print axioms` in the tests, `scripts/classical-free/REP19.txt` |
