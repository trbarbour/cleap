# Step REP2 (December 2026): a generated query against a supplied term

Brief `doc/TASK-REP2.md`. Report `doc/reports/REPORT-REP2.md`. Tests are in `Cleap/Tests/REP2Follows.lean` unless another file is named.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `SharedClaim`, `TwoClaim` (tests): the statement by hand | brief, item 1 | T1 |
| `Own.outputs`, `Own.outputs_sem`: outputs that mean what they are read as, under every valuation | brief, item 1; D42 | `crossed_sem`, `crossed_follows` (T5) |
| `relabelled` and its two places (tests); `Tm.labels` in the report | brief, item 2; Q22 | `relabelled_follows`, `relabelled_places`, `read_off` in `Cleap/Tests/REP2Labels.lean` (T4) |
| `Own.L`, `owners`: the owners' types and operations as a `Runtime` | brief, item 3; D42 | the equations by computation behind each proved request |
| `Alike`, with a rule for each operation of the translation | brief, item 3; D33 | `Alike.inStep`, `program_alike` |
| `InStep.choice_pairs` | brief, item 3: the choice between pairs | `diagonal_counts`, `gOutside.follows` (T3); the decision without an alternative |
| `program_alike`, `follows_of_eq` | brief, items 3 and 4; D24, Q22 | every proved request (T1 to T4) |
| `differAt`, `not_follows` | brief, item 4: a failed search is no evidence | the refuted requests (T4, T5); `gInside` has no proof and no refutation |
| `#logic_follows` | brief, item 4; D29 | T1 to T5 |
| `Stop`, `walkF`: the first place where a proof stops | brief, item 4 | the pinned messages (T2, T4, T5) |
| `Tm.plain`: projections and `if` are refused | brief: no `match` support, projections belong to REP3 | T5 |
| The registration and rollback fixture, and the command's row in `singleDeclarationGenerators` | `doc/STREAMS.md`, delivery; CR1 and CA1 of `doc/CHECKS.md` | `Cleap/Bridge/E5Fixtures/Follows.lean` (T5) |
| `scripts/rep2/measure.lean` | brief, item 5 | report, section 6 |
| Axioms: none for `program_alike`, `follows_of_eq` and what the command adds; `propext`, `Quot.sound` for `not_follows` and the counts | L13, D29 | `#print axioms` in the modules, `scripts/classical-free/REP2.txt` |
