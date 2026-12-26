# Step REP45 (December 2026): lower bounds for five shared fields

Brief `doc/TASK-LEAN-AFTER-692.md`, REP45. Report `doc/reports/REPORT-REP45.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Field`, `obs`, `hide_iff` for `n` coins | witnesses for five fields need six coins; D24 | definitions; agreement in an order is an equality of finite trees |
| `swap`, `blind`, `swap_iff` | the check of the largest witness must stay affordable | theorem: for these pieces one question about the later fields decides agreement |
| `wrap`, `env`, `obs_goes`, `same_iff` | brief: real source pieces and one common environment | theorem: the trees agree exactly if the programs do, for any number of coins |
| `Wit`, `Names`, `Wit.move`, `Wit.sees` | brief: one shape and its permutations, transported | theorems, for any names in any nesting |
| `ordersOf`, `orders_names`, `mem_ordersOf` | a count over the labels holds in every nesting | theorems |
| `mixed_two` | brief: alternative groups; the exact criterion | theorem, where five or more fields are left |
| `neededOf`, `Enough`, `Enough.rename` (tests) | brief: necessary orders and alternative groups | definitions; theorem |
| `must`, `only` (tests) | a witness gives a necessary set of orders | theorems, for any number of fields |
| `rep_only`, `one_only`, `two_only` (tests) | brief: seek necessary orders | kernel-checked: 14 witnesses against all 552 orders |
| `decides_iff`, `lower`, `least`, `counts` (tests) | brief: proved lower and upper bounds within the five-field family | theorems |
| `few_left` (tests) | brief: the actual parity predicate, with zero and one remaining field | theorem |
| `upDown_enough`, `another_least` (tests) | brief: allow replacement by tests omitted from the upper bound | theorems |
| `four_recovered` (tests) | brief: recover the four-field criterion as a control | theorem |
| `one_less` (tests) | broken control | theorem: no order of `chosen` can go |
| `scripts/rep45/orders.py` | a second reading of the claims that shares no code with Lean | program with assertions |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP45.txt` |
