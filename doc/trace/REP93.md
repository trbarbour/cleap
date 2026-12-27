# Step REP93 (December 2026): the number of tails for each set of fields

Brief REP93 of the work packages after #976 (`TASK-LEAN-AFTER-976.md`, #1017). Report `doc/reports/REPORT-REP93.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Glued`, with a decision for given lists | brief: the deletion equations alone; Q22 | definition; nothing about the tails or the surplus |
| `exact`, `tails` | brief: counts by exact support | functions; `exact_iff` |
| `tails_without`, `tails_seqs`, `support_of`, `Glued.support` | brief: formalise the recurrence | theorems, for any number of fields and any surplus |
| `level`, `Glued.level` | brief: a version free of subtraction | function and theorem |
| `gap`, `Glued.gap`, `Glued.same_size` | review: `c − a` depends only on size | theorems |
| `Glued.single_there`, `Glued.pair_there`, `Glued.long` | brief: exclusions for absent nonempty extras | theorems |
| `Glued.short_room`, `Glued.empty_once`, `Glued.pair_count` | brief: the separate empty cases | theorems |
| `seven`, `seven_long` (tests) | common delivery: an importing client | theorems |
| `values`, `all_sets` (tests) | brief: tabulate the empty cases | kernel-checked |
| `absent_three`, `counted` (tests) | three is the best possible | kernel-checked |
| `twice_two`, `empty_twice` (tests) | brief: repeated extras, a repeated empty tail | kernel-checked, theorem |
| `empty_pair`, `empty_four` (tests) | the empty list in the surplus | kernel-checked |
| `needs_distinct`, `needs_empty`, `needs_no_empty`, `wrong_order`, `one_less` (tests) | common delivery: adverse controls | kernel-checked, theorem |
| `scripts/rep93/tables.py` | a second reading that shares no code with Lean | program with assertions |
