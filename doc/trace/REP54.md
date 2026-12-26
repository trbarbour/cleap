# Step REP54 (December 2026): five-field necessity among all orders

Brief `doc/TASK-LEAN-AFTER-754.md`, REP54. Report `doc/reports/REPORT-REP54.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Dep`, `Within`, `Alike_`, `show_same` | a client may see a coin only where the environment shows it; D24 | theorems, for environments with any number of coins |
| `link`, `extra`, `chain` | brief: witnesses that force deletion groups, where an extra letter forces all private coins | theorem, for any length and any number of extra fields |
| `fields`, `pieces`, `split` | brief: all positions, and extra demands before the result | theorem: the exact set of orders, of all orders |
| `bare`, `full`, `last` | brief: check the singleton and full-tail cases separately | theorems |
| `IsOrder`, `Decides` | orders that ask for every field; the meaning of steps REP38 and REP45 | definitions; `same_meaning` in the tests |
| `need_tail`, `need_empty`, `need_field` | brief: necessity without assuming the answer | theorems about every family that decides |
| `decides_iff`, `least` | REP46 left the converse of its condition open; Q22 | theorems, for bits in any nesting and of any number |
| `every_`, `all_counts` (tests) | brief: all 872 orders | theorems |
| `five_least`, `least_numbers`, `six_lower` (tests) | brief: a lower bound | theorems |
| `computed`, `short_fails` (tests) | common delivery: an importing client | theorems; a question about all programs answered by a computation |
| `two_of_five`, `three_of_five`, `three_of_four`, `one_of_five`, `behind_one`, `empty_group`, `last_group` (tests) | brief: the shapes named there | kernel-checked for all orders of three, four or five labels |
| `one_less`, `early_extra`, `no_look` (tests) | broken controls | theorems |
| `run_two` (tests) | the witness as programs of step C6's language | kernel-checked on the translated programs |
| `scripts/rep54/groups.py` | a second reading of the claims that shares no code with Lean | program with assertions |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP54.txt` |
