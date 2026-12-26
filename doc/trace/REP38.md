# Step REP38 (December 2026): which tests four shared fields need

Brief `doc/TASK-LEAN-AFTER-654.md`, REP38. Report `doc/reports/REPORT-REP38.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `one_known` | brief: prove another redundancy; Q22 | theorem: after the result the two environments are in one state, or a field is known in both |
| `Known.put`, `Known.take` | a known field may be put into a later order or taken out of it | theorems |
| `chosen`, `parity_iff` | brief: an upper bound within the family | theorem, for any number of fields in any nesting |
| `mixed` | the exact criterion needs every redundancy, not one | theorem, where four or more fields are left |
| `Tree`, `Field`, `Piece`, `obs` | witnesses are checked by computation; D24 | definitions; agreement in an order is an equality of finite trees |
| `hide_iff`, `hidden_iff` | brief: use REP29's witness techniques, hiding behind a field | theorems, for any field with a coin of its own |
| `env`, `Piece.tm`, `obs_goes`, `same_iff` | brief: actual source pieces and one common environment | theorem: the trees agree exactly if the programs do |
| `Names`, `obs_map`, `Wit.move` | brief: a justified relabelling map, checking the effect of nesting | theorems, for any order of the four fields in any nesting |
| `labels`, `mem_labels` | a renamed order may list the fields before the result in another order | theorem; all 189 are checked |
| `rep_only`, `wOne_only` (tests) | brief: separate representative orders | kernel-checked: ten witnesses against all 189 labelled orders |
| `shapes` (tests) | brief: the effect of nesting | theorem: four bits have five nestings |
| `only`, `one_or_two` (tests) | brief: agreement on all other retained tests | theorems |
| `decides_iff`, `least`, `least_fewer`, `counts` (tests) | brief: proved lower and upper bounds within this family, and the reduction from 108 to 92 | theorems |
| `three_recovered`, `three_dropped`, `chosen_three` (tests) | brief: first recover a known necessity witness and a dropped order | kernel-checked; theorems |
| `scripts/rep38/orders.py` | a second reading of the claims that shares no code with Lean | program with assertions |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP38.txt` |
