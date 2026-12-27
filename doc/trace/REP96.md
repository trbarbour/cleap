# Step REP96 (December 2026): when an exact count survives a cut

Brief `doc/TASK-LEAN-AFTER-976.md`, REP96 (PR 1017). Report `doc/reports/REPORT-REP96.md`. Base `d4b040b4` (PR 1005), which has REP69 (landed with others in PR 926) and REP76 (PR 933).

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Judged`, `Known`, `judge` | brief: a private result type that tells the count of the explored term from the count justified for the text | each constructor holds its proof; `low_text`, `low_explored`, `low_justified` |
| `go_stable`, `count_stable`; D23, D24 | brief: a sufficient condition from the fuel hypothesis | theorems: no cut match, so the same client at every larger fuel |
| `valued_mono`, `low_below` | what is known after a cut | theorem: a lower bound for every larger fuel |
| `valued_all`, `size_all`, `low_full` | an exact count that survives a cut match | theorem; `cut_and_right` (test) |
| `Setting`, `judge_justified` | brief: the sufficient condition itself | theorem, from typing, the reader and one adequate fuel |
| `test_mono`, `lift_mono`, `refined` | the fuel hypothesis for generated queries | theorem, from REP76's agreement |
| `world`, `run_typed`, `shares_same`, `text_valued`, `setting` | brief: existing agreement and completeness | theorems, on REP35, REP37, REP44, REP51, REP59 |
| `Whole`, `lift_whole`, `judgeQuery_justified` | the condition is met in practice | theorem: always, from fuel 1 and the text's node bound on |
| `no_fuel`, `coins_only` (tests) | brief: zero fuel | `Cleap/Tests/REP96Client.lean` |
| `short_budget`, `spent_and_right` (tests) | brief: exhausted node budget | the same |
| `idle_unknown` (test) | brief: an unused unknown | the same |
| `cut_first` (test) | brief: a branch cut before the first answer | the same |
| `empty_queue` (test) | brief: an empty queue isn't source completeness | the same |
| `right_unknown` (test) | the condition isn't necessary | the same |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP96.txt` |
