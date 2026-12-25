# Step REP23 (December 2026): which continuations distinguish residual pairs

Brief `doc/TASK-LEAN-AFTER-554.md`, REP23. Report `doc/reports/REPORT-REP23.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Joint`, `SameRel`, `sameRel_iff_obs` | brief (projected joint relation) | the relation says the same as `Obs` |
| `Test`, `refine`, `refines`, `guards` | brief (visible field tests, conjunctions) | `rel_refine`, `rel_guards` |
| `rel_iff_tests`, `rel_iff_two`, `hasAnswer_single` | brief (the equivalence; singleton tests for the reverse) | `two_tests_tell`, `each_needed` (tests) |
| `rel_refines`, `refines_append`, `refines_congr`, `refines_guards` | brief (repeated refinements compose) | the statements, for every program |
| `Residual`, `Valu`, `close`, `Residual.Ext`, `Residual.rel_iff` | brief (finite pair, private environment, condition, one valuation) | `diag_rel`, `indep_rel` (tests) |
| `Residual.refine`, `Fixed`, `Residual.ext_refine`, `Residual.refine_prog` | review of PR 554 (keep the joint relation through later constraints) | `choice_fails` (test): `Fixed` can't be dropped |
| `Whole`, `every_client_iff`, `Residual.Defined.whole` | brief (which continuations; the exact limit) | `lazy_tells` (test): `Whole` can't be dropped |
| `Unused`, `Unused.sameRel`, `Unused.twice` | brief (an unused private bit) | `padded_unused`, `padded_clients` (tests) |
| `rel_answers`, `answers_iff_tests` | brief (checked correspondence to an existing client) | `library_pairs`, `running` (tests) |
| `same_projections`, `one_test_fails`, `second_diag`, `second_indep` (tests) | brief (diagonal against independent; a second read) | `Cleap/Tests/REP23Separate.lean` |
| `count_tells`, `hidden_tells` (tests) | brief (counting extensions, hidden witness) | `Cleap/Tests/REP23Separate.lean` |
| `rerun_fails` (test) | control: a refinement must bind the pair once | `Cleap/Tests/REP23Separate.lean` |
| The import of `Cleap.Bridge.REP23Residual` in `Cleap/Bridge/E9Tests.lean` | J3 of `doc/TASK-E5.md`: every bridge module is seen by the registration check | `#registration_complete` |
| Axioms: `propext` | common brief; L13 | `#print axioms` in the tests, `scripts/classical-free/REP23.txt` |
