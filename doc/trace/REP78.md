# Step REP78 (December 2026): the lower bound for seven shared fields

Brief `doc/TASK-LEAN-AFTER-867.md`, REP78. Report `doc/reports/REPORT-REP78.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `tight_words`, `runs_normal` (`Cleap/Bridge/REP78Word.lean`) | brief: bridge the word predicate to REP61's normalized list, with the empty tail as an explicit premise | theorems |
| `none_of_normal`, `above_low` (same) | brief: join REP61 and REP62 | theorems, by REP61's `normalize` and `tight_iff` |
| `none`, `one_more`, `bound_seven` (tests) | brief: no assumption about an extra tail | theorems, by REP62's `no_seven`; 1,958 kernel-checked |
| `above`, `totals`, `seven_lower` (tests) | brief: 6,397 for arbitrary fixed orders, with the strict part of the empty prefix | theorems, by REP68's `least_by` |
| `decides_same`, `nothing_gained`, `repeated` (tests) | brief: discarded repetitions can't improve the bound | theorems, by REP68's `tidy` |
| `six_reached`, `one_place` (tests) | adverse: fewer fields add nothing | theorem, by REP53 and REP68; kernel-checked |
| `no_empty` (tests) | adverse: a table without the empty tail | kernel-checked instance |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP78.txt` |
