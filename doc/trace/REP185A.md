# REP185A — the empty list and three absent ones, second part

Brief REP185 in `doc/TASK-LEAN-AFTER-1508.md`, review `doc/REVIEW-LEAN-AFTER-1508.md`; first part [REP185](REP185.md). Report `doc/reports/REPORT-REP185A.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Bare.Table`, `Table.of_extras` | tables without the empty tail, as step REP149 has them for one list | theorem |
| `Bare.refuted_sound` | step REP151B's search with several open lists, for these tables | theorem |
| `Is`, `Is.move`, `Is.keeps` | REP185: relabelling, reversals too | theorems |
| `facet_fam`, `Is.facet` | REP185: faces with only the empty list are bijective tables (REP84), and they have to agree | theorems |
| `Lesson`, `closed` | a search on six fields ends a pattern | theorem |
| `Node`, `Way`, `route`, `route_sound` | many short searches instead of a monolithic one | theorem |
| `decode_turn`, `decode_encode`, `forced` | the kernel meets equal patterns again and follows each once | theorems |
| `REP185AData` | certificates; written by `scripts/rep185a/certificates.py` | checked in `ends_*`, `named_*`, `moved_*`, `fair_*` |
| `covered_*`, `no_common`, `in_classes` | all patterns of `REP185.rest` for all orders of the fields and lists | in the kernel |
| `arranged` | step REP111's arrangement for the six fields without a common one | theorem |
| **`none_left`** | REP185: a kernel exclusion, here for all classes | theorem, for fields of any type |
| `remains` | the importing client: step REP175A's join without its second case | theorem |
| `needs`, `needs_kids`, `others`, `four` | controls | in the kernel; theorem |
| `Audit/examples/Cleap.*.REP185A*.entry` | E4, I10.3: every module has one category; nothing in the library uses the study | `lake exe inventory` |
| Axioms: `propext`, `Quot.sound` at most | common rules; L13 | `#print axioms` in `REP185ANone`, `scripts/classical-free/REP185A.txt` |
