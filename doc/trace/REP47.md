# Step REP47 (December 2026): which tests four shared fields force

Brief `doc/TASK-LEAN-AFTER-726.md`, REP47. Report `doc/reports/REPORT-REP47.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `full`, `counts` (tests) | brief: all canonical prefixes with every distinct-letter tail, complete ones too; Q22 | definition; 168 orders with REP29's 108 among them, checked in each nesting |
| `Req`, `Req.sees`, `requirements` (tests) | brief: a fixed omitted field and a nonempty target tail, and the associated deletion group | definitions; 140 groups |
| `v11`, `v02`, `cases` (tests) | brief: one representative of each size; a common environment and a source pair | the two witnesses that REP38 doesn't have, and ten of its own |
| `every`, `mem_every`, `cases_only` (tests) | brief: differing exactly on the group | kernel-checked: twelve witnesses against all 261 orders over the labels |
| `witness` (tests) | brief: transport only by proved symmetries | theorem, by `Wit.move` of step REP38, for any names in any nesting |
| `forced`, `always`, `always_count` (tests) | brief: which groups force a test | theorems: each of the 140, and 20 orders that every deciding family has |
| `blocks`, `least` (tests) | brief: proved bounds | theorem: at least 57 |
| `all_hit` (tests) | brief: any smaller deciding family | theorem: the groups force no more than 57 |
| `one_recovered`, `complete_seen` (tests) | brief: recover a known REP38 control in the enlarged universe | kernel-checked |
| `without_group` and an example (tests) | adverse control; first failure | theorem for every group; kernel-checked |
| `scripts/rep47/groups.py` | brief: check the enlarged universe independently; seek the witnesses | program with assertions, over the interpreter of `scripts/rep38/orders.py` |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP47.txt` |
