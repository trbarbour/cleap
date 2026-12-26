# Step REP61 (December 2026): the structure of a tight table

Brief `doc/TASK-LEAN-AFTER-811.md`, REP61. Report `doc/reports/REPORT-REP61.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Tight`, `tight_iff`, `tight_quick` | brief: REP53's property that each tail does its own work; Q22 | theorems |
| `keep`, `Tight.keep`, `keep_passes`, `none_above` | brief: restriction to some of the letters | theorems, for any number of fields |
| `Tight.erased` | brief: filtering whole words is not erasing letters | theorem |
| `Tight.no_single`, `Tight.one_way`, `Tight.three`, `Tight.trans` | brief: no singletons, one orientation per pair, transitivity from triples | theorems |
| `place`, `arrange`, `Tight.arrange_runs`, `Tight.runs_unique` | brief: the order of the fields, explicitly | functions and theorems |
| `move`, `move_back`, `rename`, `unname`, `normalize` | brief: normalization permutation and its inverse | functions and theorems |
| `tailsFor`, `oneTable`, `oneTable_meets`, `oneTable_length` | what restriction gives a client: one table for all places | theorems |
| `four_normal`, `four_unique` (tests) | brief: explicit normalization | kernel-checked |
| `six_parts`, `one_table_iff`, `pairs` (tests) | common delivery: an importing client, a positive and an adverse pair | theorems, kernel-checked |
| `no_cycle`, `cycle_fails`, `one_field`, `erased`, `wrong`, `empty_needed` (tests) | brief: directed triangle, malformed order, one letter | theorems, kernel-checked |
| `scripts/rep61/tight.py` | a second reading that shares no code with Lean | program with assertions |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP61.txt` |
