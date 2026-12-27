# Step REP84 (December 2026): two tails too many, seen on fewer fields

Brief REP84 of `doc/TASK-LEAN-AFTER-928.md` (#976). Report `doc/reports/REPORT-REP84.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Surplus` | brief: a deletion multiset of all requirements plus deletions of `p` and `q` | definition, for any number of lists |
| `Surplus.keep` | brief: restrict by keeping whole words on a subset; the new surplus counts | theorem |
| `two_left`, `faces`, `face_tight` | brief: which six-letter faces must be tight | theorems, for five fields or more, and for any surplus |
| `Surplus.oneMore` | one list left: the case of step REP71 | theorem; the impossibility of that case isn't assumed |
| `Surplus.passes_iff`, `tight_iff_none`, `Surplus.size` | link to the condition of step REP46 and the tight tables of step REP61 | theorems |
| `Surplus.erase`, `free_iff`, `erase_iff`, `erase_passes` | brief: when removing a present word preserves membership | theorems |
| `same_fields`, `disjoint`, `nested`, `overlapping`, `with_empty`, `both_empty`, `twice`, `all_tight` (tests) | brief: identical, disjoint, nested and overlapping supports, including empty | kernel-checked |
| `absent` (tests) | brief: do not assume that `p` or `q` occurs | a table without them, kernel-checked |
| `other_two`, `last_empty`, `short`, `damaged` (tests) | adverse controls | kernel-checked |
| `scripts/rep84/faces.py` | a second reading that shares no code with Lean | program with assertions |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#guard_msgs` on `#print axioms` in the tests, `scripts/classical-free/REP84.txt` |
