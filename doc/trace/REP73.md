# Step REP73 (December 2026): the extra list is no tail, and the cycle of three

Brief `doc/TASK-LEAN-AFTER-867.md` (#928), REP73, and case A of the note on one extra tail there. Report `doc/reports/REPORT-REP73.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Missing` | brief: only the explicit projection equations for a missing `w`; Q22 | definition; nothing about the number of tails or their source |
| `pre`, `Missing.pre_length`, `Missing.distinct`, `Missing.both`, `Missing.not_three` | how many tails give a list | theorems |
| `Missing.face` | brief: omitting each letter of the support gives a tight table | theorem |
| `Missing.three` | brief: exclude singleton and pair supports | theorem |
| `Missing.one_way`, `Missing.cycle_only` | brief: the induced tournament is ordered, or has just the support triangle | theorems |
| `Missing.outside` | brief: the triangle is a consecutive block | theorem |
| `Missing.turn` | not in the brief: `w` goes round as the cycle does, so half of its orders needn't be tried | theorem |
| `Way`, `Way.sorted`, `Ordered`, `Block`, `Missing.shape` | brief: represent each omitted-letter ordering explicitly | theorems; the listings are computed |
| `seven` (tests) | common delivery: an importing client | theorem |
| `round_after`, `round_before`, `round_back` (tests) | brief: both orientations | kernel-checked |
| `in_order`, `in_order_four`, `three_round`, `blocks` (tests) | the shapes do occur, with their orders | kernel-checked |
| `split` (tests) | brief: an outside vertex that splits a cycle | theorem |
| `small`, `against`, `present` (tests) | adverse controls; the hypothesis that `w` is no tail is needed | theorems, kernel-checked |
| `scripts/rep73/shapes.py` | a second reading that shares no code with Lean | program with assertions |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP73.txt` |
