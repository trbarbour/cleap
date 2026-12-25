# Step REP27 (December 2026): clients that share a result in an environment that is a pair of bits

Brief `doc/TASK-LEAN-AFTER-562.md`, REP27. Report `doc/reports/REPORT-REP27.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `envTests`, `pair_env_iff` | brief: prove a sufficient family for a fixed closed pair of bits; Q22 | theorem |
| `envOrders`, `test_order`, `envTests_order`, `test_iff_demands` | brief: ordered joint tests of all three positions; work from REP18 and REP5 | theorems |
| `Touched`, `piece_touches`, `known_across`, `cross`, `res_two` | brief: a delayed or unused field, asked for after the result | theorems; they justify leaving out `(y, x₁, x₂)` and `(y, x₂, x₁)` |
| `Traced`, `demands_traced`, `demands_swap`, `two_res` | brief: place order | theorems; they justify leaving out `(x₂, x₁, y)` |
| `env_same` | the environment is the same in both programs | theorem; orders without the result need no test |
| `OnlyBy`, `none_redundant` (tests) | the family has no test to spare | `Cleap/Tests/REP27Env.lean`, kernel-checked |
| `not_separately` (tests) | brief: compare testing each position separately with joint tests; waits; unused alternatives | the same file |
| `three_fields` (tests) | the limit of the rule: a larger environment needs more | the same file |
| `passes`, `fails`, `passes_sound`, `fails_sound` (tests) | the checks have to be cheap enough for CI | the build takes 10 seconds instead of 2.5 minutes |
| `scripts/rep27/orders.py` | an independent finite test of the theorem, and the size of the smallest example | exit status; report, section 4 |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP27.txt` |
