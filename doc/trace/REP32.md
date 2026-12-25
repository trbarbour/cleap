# Step REP32 (December 2026): 23 tests for three shared fields

Brief `doc/TASK-LEAN-AFTER-625.md`, REP32. Report `doc/reports/REPORT-REP32.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Reading`, `demands_reading` | the argument follows a run choice by choice; Q22 | theorems: what a demand asks for next depends on the map alone |
| `cost`, `Within`, `demands_within` | brief: finite weights with common denominators, including unequal branch depths | definitions over all `2 ^ n` lists; theorem: every demand ends within some `n` |
| `cost_first`, `cost_again` | brief: prove the conditional reordering identity | theorems, from any map |
| `cost_le` | brief: positive weights turn zero expected additional cost into zero on every reachable run | theorem |
| `Pace` | brief: state the coupling at a first divergence | definition; `Pace.cases` and `Pace.cost` are its use |
| `Inside`, `tr_inside`, `piece_inside` | a piece that waits for its environment has to finish one field | theorems, by induction on the piece |
| `pace_fix` | review: agreement on whole runs doesn't by itself allow cancellation inside a chosen subtree | theorem: fixing the next decision keeps both orders at one pace |
| `parted`, `follow`, `one_left` | brief: derive the missing observations | theorems, for any nesting of bits |
| `fewer`, `fewer_iff` | the orders that remain, for any number of fields | theorem |
| `three_iff`, `open_follow`, `least` (tests) | brief: derive all three from the 23 | theorems for three fields |
| `two_fields_need` (tests) | brief: keep the two-field control | kernel-checked |
| `uneven`, `late`, `tossed` (tests) | brief: a prefix whose alternatives are consumed in a different order | kernel-checked |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP32.txt` |
