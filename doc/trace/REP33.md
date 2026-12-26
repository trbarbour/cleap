# Step REP33 (December 2026): an independent search for a pair that 23 tests miss

Brief `doc/TASK-LEAN-AFTER-625.md`, REP33. Report `doc/reports/REPORT-REP33.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `scripts/rep33/separate.rs`, `sweep`, `deep` | brief: vary REP29's bounded search over uneven demand depths and shared choices, without the averaging argument; Q22 | exhaustive enumeration by dynamic programming; outputs in `scripts/rep33/results/` |
| `scripts/rep33/run.sh` | brief: freeze grammar, sizes and symmetry reductions; replayable inputs | one command repeats every search of the report |
| `power` | brief: first recover a known necessary-order witness and the REP27 two-field separation | report, section 3; `found_right`, `two_first`, `two_second` |
| `lean` (one of the 23 left out) | adverse control: a search that can't find a pair in an open order would show nothing | report, section 3; `nearMiss_right` |
| `see`, `confirm` | a hash may collide, so a hit needs a second check | every pair in the outputs passed it |
| `places` | a client can see whose coin was tossed; a search with one place for all coins leaves that out | report, section 4; `sampledPlaces_right` |
| `Row.Right`, `Row.check_sound` (tests) | brief: translate back to actual source pieces and check all 26 in Lean | theorems; the search and Lean agree on every pair in the module |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP33.txt` |
