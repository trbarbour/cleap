# Step REP92 (December 2026): a third environment doesn't force an eighteenth order

Brief `doc/TASK-LEAN-AFTER-928.md`, REP92 (PR 976). Report `doc/reports/REPORT-REP92.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `field`, `shown`, `named_shown` | brief: start with the actual construction, add environments with more revealing fields | definitions; the two environments of REP75 are members |
| `form`, `read_form`, `form_inj` | which orders see everything, if the environment is known | theorems |
| `form_drop`, `comp`, `full`, `form_last`, `own_all` | the same, for all other orders | theorems |
| `sixteen`, `sixteen_clients` | brief: a checked limitation on these witnesses | theorems, for all pieces of the model and all clients |
| `first_shows` | brief: does an order that exposes both fields together defeat the strategy | theorem |
| `third`, `third_right`, `third_path` | brief: a concrete adaptive strategy | theorems |
| `JudgesOwn`, `seventeen`, `seventeen_exact` | brief: a stronger bound or a limitation | theorem: 17 is exact for the family |
| `outside`, `outside_fails`, `scripts/rep92/search.py` | brief: distinguish a limit of this family from a universal upper bound | in the kernel; finite search |
| Copy of `need_first`, `need_second`, `all_empty` | their testers in REP75 are right for all environments, here only for the family | theorems |
| `Audit/examples/Cleap.*.REP92*.entry` | E4, I10.3: every module has one category; nothing in the library uses the study | `lake exe inventory` |
| Axioms: `propext`, `Quot.sound` at most | common rules; L13 | `#print axioms` in the tests, `scripts/classical-free/REP92.txt` |
