# Step REP17 (December 2026): a generated `match` that uses neither field

Brief `doc/TASK-LEAN-PARALLEL-501.md`, REP17. Report `doc/reports/REPORT-REP17.md`. `T` is `Cleap/Tests/REP17Constructor.lean`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| The queries and the check of the lifted text (T) | brief, item 1: does the compiler keep the demand of the constructor? | `pairsQ` against `wildQ`, `same_in_lean` (T) |
| `Tests` | brief, item 2: equations at zero and a successor; failure, cut, guard, choice | `pairs_tests`, `fail_case`, `cut_case`, `guard_case`, `choice_case` (T) |
| `Shown`, `seen_step`, `seen_step_iff` | brief, item 2: one map, by exposure; D24, D33 | `other_fields`, `fields_free` (T) |
| `SeenFollows` | brief, item 2: an observer outside C6's terms; Q22 | `follows_not_enough` (T); `seen_not_definable` of step REP5 |
| `trail`, `report`, `seen_run`, `report_eq` | brief, item 2: the bridge to REP9's `seen` | `diag_report`, `pairs_waits`, `pairs_report`, `nest_report` (T) |
| `Covers`, `report_iff`, `covers_of_placed` | brief, item 2: an independent table of origins | `field_covers`, `nest_covers`, `missing`, `wrong_table` (T) |
| `sameRun`, `round_level` | brief, item 3: sufficient and tight budgets at every level | `diag_round`, `pairs_round`, `pairs_cut` (T) |
| `Known` as a premise | brief, item 3: an unknown at zero | `free_zero`, `free_rounds` (T) |
| `readQ`, `wildQ` (T) | brief, item 3: a wrong function with the same value | `read_refuted`, `wild_refuted`, `constant_hidden` (T) |
| `seen_iff`, `five_with_report` | brief, item 4: one observer with explicit premises | `pairs_nest`, `diag_pairs` (T) |
| Axioms: `propext`, `Quot.sound` at most | L13, D29 | `#print axioms` in both modules, `scripts/classical-free/REP17.txt` |
