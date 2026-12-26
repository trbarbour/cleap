# Step REP71 (December 2026): the one extra list of a table with one tail too many

Brief `doc/TASK-LEAN-AFTER-867.md` (#928), REP71, and the first section of the note on one extra tail there. Report `doc/reports/REPORT-REP71.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `OneMore` | brief: coverage and 1,958 tails, with multiplicities; Q22 | definition; tails count as often as they are listed |
| `clean`, `clean_without`, `clean_oneMore` | note: "we may consider a set of injective words" | theorem, for any tails |
| `surplus`, `OneMore.one_surplus` | brief: exactly one surplus per deletion | function and theorem |
| `puts`, `targets_count`, `OneMore.count_two` | brief: include `v` itself in the count of `|v| + 2` | theorems |
| `OneMore.surplus_agree` | brief: two-deletion compatibility | theorem |
| `Parts`, `glue`, `glue_fits`, `glue_nodup` | brief: an executable reconstruction of `w` | function and theorems, for four fields or more |
| `parts_unique`, `glue_without`, `extra`, `OneMore.extra_without`, `OneMore.extra_only` | brief: the reconstruction is unique | theorems |
| `OneMore.erase_tight`, `OneMore.extra_twice`, `OneMore.two_cases` | note: two cases remain; what steps REP72 to REP74 are about | theorems; the absence of a tight table is a hypothesis |
| `tight_extra`, `any_word`, `computed` (tests) | brief: empty and full support | theorem, kernel-checked |
| `seven` (tests) | common delivery: an importing client | theorem |
| `absent`, `empty_only` (tests) | both cases do occur, for four fields | kernel-checked |
| `cycle`, `two_fit` (tests) | brief: the three-letter cycle | theorem, kernel-checked |
| `disagree`, `twice`, `repeated`, `two_more`, `count_example` (tests) | brief: incompatible orderings, repeats | theorems, kernel-checked |
| `scripts/rep71/small.py` | a second reading that shares no code with Lean | program with assertions |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP71.txt` |
