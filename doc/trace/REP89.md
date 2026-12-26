# Step REP89 (December 2026): 6,398 orders for seven shared fields

Brief `doc/TASK-LEAN-AFTER-928.md`: the bound of 6,398, which no single step has. Report `doc/reports/REPORT-REP89.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `partners`, `six_apart`, `complete` (`Cleap/Tests/REP89Join.lean`) | the premise of REP74's `only_empty` | theorems, by REP62's `found_six` and REP74's `six_tight`; kernel-checked: the six differ |
| `to_absent` (same) | REP71 and REP74 say in different ways that one list is there once more | theorem |
| `two_more` (same) | no table with 1,958 tails | theorem, by REP71's `two_cases`, REP72's `no_empty_surplus`, REP74's `absent_nil`, REP78's `none` |
| `seven_lower`, `total_seven`, `nothing_gained` (same) | the bound for any orders | theorems, by REP68's `least_by`; kernel-checked sum |
| `both_kinds` (same) | adverse: four fields have tables of both kinds | theorem, by REP71's examples |
| `missing`, `wrong_letters` (same) | brief: a missing table and a wrong permutation | kernel-checked |
| `outside` (same) | brief: a control outside the stated client class | theorem, by REP43's `two_clients` |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP89.txt` |
