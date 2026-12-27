# Step REP87 (December 2026): two fields that settle each other, do nine tests decide

Brief REP87 of the work packages after #928 (`TASK-LEAN-AFTER-928.md`, #976). Report `doc/reports/REPORT-REP87.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Mutual`, `nine_mutual`, `Mutual₂`, `mutual_env` | brief: each field initially needs a choice and either settles the other; derive `y` and `2y` | theorems, for trees and for programs |
| `mutual_decide` (tests) | the same for every client and two environments | theorem |
| `Fresh`, `nine_fresh`, `Apart₂`, `apart_env` | step REP80's open case beyond mutual settling | theorems |
| `no_toss`, `OwnPlaces`, `places_decide` | a condition that can be read off the source, with `Tm.Avoids` of step REP18 | theorems |
| `Shared`, `shared_iff` (tests) | common delivery: the first obstruction, stated precisely | the statement, and a proof that it is all that is left; the statement itself is open |
| `alias_*`, `opposite_around`, `crossed_twice` (tests) | brief: two aliases of one coin, then distinct functions of a shared draw | kernel-checked |
| `hidden_one` (tests) | brief: hidden choices with constant returned values | kernel-checked |
| `around` (tests) | brief: private tosses around each read | kernel-checked, in each of these environments |
| `thrice_same` (tests) | common delivery: an importing client | theorem |
| `only_twice`, `not_alias`, `collision`, `collision_left` (tests) | negative controls | kernel-checked |
| `scripts/rep87/settle.py` | a second reading that shares no code with Lean, also of the open case | program with assertions |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#guard_msgs` on `#print axioms` in the tests, `scripts/classical-free/REP87.txt` |
