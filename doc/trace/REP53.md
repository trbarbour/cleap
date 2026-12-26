# Step REP53 (December 2026): 1,099 tests for six shared fields

Brief `doc/TASK-LEAN-AFTER-754.md`, REP53. Report `doc/reports/REPORT-REP53.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `text`, `table`, `parse`, `table_read` (tests) | brief: independently parse the words; the data is untrusted | kernel-checked: the table prints as the note's text, and reading that gives the table |
| `refused` (tests) | note: reject invalid tokens and repeats | kernel-checked |
| `under`, `fills`, `fills_iff` | brief: report the kernel cost; many comparisons for six fields | theorem: the check says exactly that all wanted lists are there |
| `quick`, `quick_covers`, `quick_passes` | brief: use landed REP46 | theorems: the check of step REP46 with the same answer, and its condition; Q22 |
| `at_a` to `at_f`, `six_passes` (tests) | brief: small lemmas under normal limits | kernel-checked, one for each field |
| `candidate`, `candidate_iff`, `decides_iff` (tests) | brief: reuse the smaller tables; the client theorem for six leaves in any nesting | theorems, by `enough` and `family_meets` of step REP46 |
| `counts`, `numbers`, `candidate_least` (tests) | brief: least size under the sufficient criterion | theorems, by `least` of step REP46 |
| `no_room`, `one_each`, `nodup`, `six_nodup` | note: no repeats, each deletion exactly once | theorems, from the number and the condition |
| `eq_of_without`, `no_exchange`, `without_one`, `exchanged`, `computed` | brief: corrupt a letter, omit a full tail, exchange a word for a duplicate | theorems for every tail; three cases computed |
| `copies_miss`, `fits_clash`, `no_extension` (tests) | brief: the review's `abdec` obstruction | theorem, for any list that has the copied tails |
| `swap_same`, `swap_differs` (tests) | delivery: an importing client | kernel-checked: all 1,099 orders for two pairs of programs |
| `scripts/rep53/tails.py` | a second reading that shares no code with Lean | program with assertions |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP53.txt` |
