# Step REP98 (December 2026): two environments that share coins differently and look the same

Brief `doc/TASK-LEAN-AFTER-976.md`, REP98 (PR 1017). Report `doc/reports/REPORT-REP98.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `env`, `same_zero` | brief: two concrete four-field environments with the same all-fields tree, sharing a coin differently | theorem, for all pieces |
| `left`, `comps`, `comps_only` | brief: selected pieces | `comps_only` by evaluation, `left_right` a theorem |
| `one_tells` | brief: a separating continuation | by evaluation |
| `quiet`, `first_fields` | brief: test every possible first field | theorem; `first_fields` by evaluation |
| `Tester.either`, `tree`, `tree_right` | brief: a decision tree for this family | theorems |
| `wasted`, `nine_least`, `nine_exact`, `eight_exact` | brief: a checked obstruction for this family | theorems |
| Report, section 6 | brief: no global eighteenth order from one failed strategy | none claimed |
| `swapped`, `asks_one`, `one_zero` (tests) | common rules: positive and adverse controls | by evaluation |
| `Audit/examples/Cleap.Bridge.REP98Pair.entry`, `Audit/examples/Cleap.Tests.REP98Shared.entry` | E4, I10.3: every module has one category; nothing in the library uses the study | `lake exe inventory` |
| Axioms: `propext`, `Quot.sound` at most | common rules; L13 | `#print axioms` in the tests, `scripts/classical-free/REP98.txt` |
