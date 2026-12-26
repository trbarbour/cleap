# Step REP68 (December 2026): 1,099 is the least number of orders for six fields

Brief `doc/TASK-LEAN-AFTER-811.md`, REP68. Report `doc/reports/REPORT-REP68.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `candidate_orders` (tests) | brief: all candidate orders well formed | theorem, for up to six fields in any nesting |
| `six_least` (tests) | brief: the exact minimum in one client theorem; Q22 | theorem |
| `value_at`, `again_run`, `again_put`, `again_take`, `fresh` | brief: repeated orders, a family outside the universe | theorems about runs |
| `tidy`, `tidy_iff`, `decides_any`, `least_any` | brief: wrong prefix ordering, a family outside the universe | theorems, for any number of fields |
| `least_nodup`, `repeated` | brief: repeated orders | theorems |
| `least_by`, `seven_lower` | brief: the seven-field lower bound from landed results | theorems |
| `reversed`, `doubled`, `changed`, `moved`, `one_less` (tests) | common delivery: positive and adverse controls | theorems, kernel-checked |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP68.txt` |
