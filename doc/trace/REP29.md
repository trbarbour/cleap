# Step REP29 (December 2026): clients that share a result in an environment with three fields

Brief `doc/TASK-LEAN-AFTER-588.md`, REP29. Report `doc/reports/REPORT-REP29.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `orders`, `fields_iff` | brief: which tests suffice for three shared fields; Q22 | theorem, for any nesting of bits; 26 orders for three |
| `demands_again`, `before` | brief: try a canonical ordering before the result, from the landed demand laws | theorems, from `Traced` of step REP27 |
| `piece_touches`, `known_across`, `like_skip`, `like_env`, `left_out` | brief: try at most two unread fields after the result | theorems; they justify leaving out every order that asks for all fields that are left, if these are two or more |
| `client`, `client_iff` | an order is a client of the language | theorem |
| `Shape`, `like_iff`, `demands_run`, `sameAfter_iff` | the examples have to be checked by the kernel, for all runs | theorems |
| `everywhere`, `everywhere_iff` | an executable example of the theorem; prefer a decision to a bounded check | theorem; used in `again_same` and `once_differs` |
| `needed_orders`, `OnlyBy`, `needed`, `any_family` (tests) | brief: report irredundant families separately | `Cleap/Tests/REP29Pairs.lean`, `REP29Deep.lean`, `REP29Three.lean`, kernel-checked: 23 of the 26 |
| `open_orders` (tests), `scripts/rep29/open_orders.py` | the other three: say what isn't proved | argument on paper and bounded search; report, section 4 |
| `one_field_fails` (tests) | brief: REP27's `three_fields` as a negative control | kernel-checked |
| `again_same`, `once_differs` (tests) | brief: a piece that first enters the environment while it computes, and one that ignores it | kernel-checked |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP29.txt` |
