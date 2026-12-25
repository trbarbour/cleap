# Step REP24 (December 2026): how many search occurrences a total valuation represents

Brief `doc/TASK-LEAN-AFTER-554.md`, REP24 (PR 562). Report `doc/reports/REPORT-REP24.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `World`, `Total`, `all`, `Asks`, `ChoiceOnly`, `closedB` | brief: a finite choice-only fragment with shared IDs | `choiceOnly_of_closedB`; `mem_all`, `all_nodup`, `all_length` |
| `Forks`, `Forks.trace`, `round_forks` | brief: an ordered demand trace; disjointness for distinct feasible paths; D23, D33 | theorems; `demands` (test) |
| `share`, `count_share`, `share_eq_one_iff` | brief: relate partial maps to their total extensions | theorems |
| `Account`, `tour`, `round`, `searchAt_round` | brief: count only completed successes, account for the frontier | theorem; `ledger` (test) |
| `visit_share`, `searchAt_count` | brief: a connection to an actual runtime transition | theorems on `KicsLean.visit` and `KicsLean.searchAt` |
| `at_most_one`, `one_place`, `shares_sum` | brief: disjointness; nothing lost at a cut or a stopped round; D12 | theorems |
| `placed`, `answer_sem`, `same_occurrence` | the same for good programs with unknowns and guards; Q22 | theorems |
| `valued`, `count_value`, `count_bounds`, `occurrences_le`, `occurrences_eq_iff`, `values_le` | brief: valuations, occurrence counts and values compared separately; D24 | theorems; `rows`, `assignments`, `apart` (tests) |
| `ignored`, `readTwice`, `sameValue`, `fails`, `needsFuel`, `stopped` (tests) | brief: ignored choice, repeated read, equal visible values, failure, fuel cutoff | `Cleap/Tests/REP24Worlds.lean` |
| `one_id_for_two`, `without_the_tag`, `uneven_counts`, `open_answer` (tests) | brief: freshness, consistency and determinism hypotheses, or why a further tag is needed | the same file |
| The import of `Cleap.Bridge.REP24Count` in `Cleap/Bridge/E9Tests.lean` | J3 of `doc/TASK-E5.md`: every bridge module is seen by the registration check | `#registration_complete` |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP24.txt` |
