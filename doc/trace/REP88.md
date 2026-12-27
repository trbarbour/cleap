# Step REP88 (December 2026): how many families of the least size there are

Brief `doc/TASK-LEAN-AFTER-928.md`, REP88. Report `doc/reports/REPORT-REP88.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Counts`, `members` (`Cleap/Bridge/REP88Count.lean`) | brief: count as sets; equal sets against lists in another order and with repetitions | definitions; `Counts.unique`; tests `orders_equal`, `repeated` |
| `Names`, `put`, `normal_any`, `tables` (same) | brief: normalize the pairs with REP61, recover the unique order; `k!` times the normalized count | theorems, by REP61's `arrange_runs` and `runs_unique` |
| `Place`, `place_iff`, `place_none`, `place_one` (same) | brief: zero and one separately | theorems; tests `table_none`, `table_one`, `one_field` |
| `Over`, `counts_over`, `family_iff`, `families` (same) | brief: prove or refute independence across prefixes before the product | theorems |
| `counted`, `normal_count`, `table_count`, `labeled` (tests) | brief: the normalized and the labeled numbers | theorems, from REP62's `found_*` and `no_seven` |
| `family_count`, `family_numbers`, `four_families` (tests) | brief: the four-field count; delivery: an importing client | theorems |
| `renamed`, `four_there` (tests) | brief: a nontrivial renaming | kernel-checked; theorem |
| `scripts/rep88/count.py` | a second way to the numbers, without the theorems | finite check |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP88.txt` |
