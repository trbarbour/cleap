# Step REP9 (December 2026): which observations suffice when a client can demand a constructor

Brief `doc/TASK-LEAN-AFTER-476.md`, REP9 (PR 476). Report `doc/reports/REPORT-REP9.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `STm`, `seen`, `andThen`, `seval`, `srun` | brief, item 1 (a typed operation that forces the constructor and continues in the same state) | `seval_andThen`, `andThen_need`, `andThen_ok` |
| `seen_known`, `andThen_known`, `force_kept` | brief, item 1 (memoised demand) | the statements, for every state |
| `seval_const`, `constant_run`, `constant_blind` (test) | brief, item 1 (not the same as a constant) | `Cleap/Tests/REP9Independent.lean` |
| `up`, `Keeps`, `eval_up`, `run_up`, `outcome_up`, `agree_up` | brief, item 1 (conservativity for the old fragment) | the `needs_` theorems reuse REP5's through `agree_up` |
| `mark`, `Meets`, `mark_sim`, `run_mark`, `srun_not_stuck`, `srun_eq`, `agree_mark` | brief, item 1 (evaluator simulation for the extension); D24 | every theorem on `SAgree` |
| `Pos`, `stup`, `asked` | brief, item 2 (sequences of demands, a stop after any prefix) | `sequences` (test) |
| `asked_again` | brief, item 2 (deleting a repeated demand preserves the full observation) | an instance in `Cleap/Tests/REP9Sequences.lean` |
| `asked_known`, `demands_fields` | brief, item 2 (the constructor before and after a projection) | the rows `seq_…` |
| `prefix_lost`, `onwards_tells` (tests) | brief, item 2 (a prefix isn't an erased completed run) | `Cleap/Tests/REP9Independent.lean` |
| `branching_runs`, `nested_same`, `tested_both` (tests) | brief, item 2 (a continuation branching on a bit) | `Cleap/Tests/REP9Sequences.lean` |
| `sclients_iff`, `stests_iff`, `pair_tests_iff`, `five_iff` | brief, item 3 (sufficiency and necessity); Q22 | `how_many`, `nested_number` |
| `needs_fst`, `needs_snd`, `needs_whole`, `needs_backward`, `needs_seen`, `four_fail`, `four_fail_rerun` (tests) | brief, item 3 (the controls, the failure of REP5's basis) | `Cleap/Tests/REP9Independent.lean` |
| `seq_…`, `unique_whole` (tests) | brief, items 2 and 3 (field orders; unique places against two coins at one place) | `Cleap/Tests/REP9Sequences.lean` |
| `scripts/rep9/enumerate.lean` | brief, item 3 (search bound, minimality criterion) | report, section 7 |
| The import of `Cleap.Bridge.REP9Basis` in `Cleap/Bridge/E9Tests.lean` | J3 of `doc/TASK-E5.md`: every bridge module is seen by the registration check | `#registration_complete` |
| Axioms: `propext`, `Quot.sound` at most | common brief; L13 | `#print axioms` in the tests, `scripts/classical-free/REP9.txt` |
