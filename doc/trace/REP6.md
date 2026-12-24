# Step REP6 (December 2026): a generated `match` on a known pair, against a supplied term

Brief `doc/TASK-LEAN-AFTER-451.md`, REP6. Report `doc/reports/REPORT-REP6.md`. Tests are in `Cleap/Tests/REP6Match.lean` unless another file is named.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `AlikePair.known`, `knownRef`, `exposes`; `Alike.exposes_fields` | brief, item 1; D33 | used by `first_step`, `second_step`, `seenOut_step` |
| `AlikePair.first_step`, `second_step` | brief, item 1: `Exposes.consumer` on both projections | the examples "the same step by exposure" |
| `AlikePair.consumer` | brief, item 2; D24: a rule that holds inside a larger term | `matched_alike`; `inside`, `sharedResult` |
| `reads_levels`, and the helper `q.name.reads` | brief, item 2: the five equations at zero and successor | `sndOut.follows.reads` |
| `Matchers`, `matched`, `matched_alike`, `follows_of_match` | brief, item 2: the all-level theorem, without taking the `match` for the owner's projection; Q22 | the proved requests; `not_owner_projection` |
| `#logic_follows_match` | brief, items 2 and 3; D29 | the pinned messages |
| `findMatch?` | brief, item 2: which `match` is admitted; item 4: what is deferred | the section "Not supported" |
| `reference`, `roundOf`, `Follows.sameRun`, `Follows.roundOf_eq`, `refReads_same` | brief, item 3: budgets by reached steps | `second_rounds`, `first_rounds`, `second_counts` |
| `hole_zero`, `hole_fails` (tests) | brief, item 3: the hole at zero | themselves |
| The rows in `multiDeclarationGenerators` and `injectionPoints`, and the fixture | brief, item 4; CR1 and CA1 of `doc/CHECKS.md` | `Cleap/Bridge/E5Fixtures/FollowsMatch.lean` |
| `scripts/rep6/measure.lean` | brief, item 4: helper counts and time apart | report, section 6 |
| Axioms: none for `follows_of_match` and what the command adds; `propext`, `Quot.sound` at most elsewhere | L13, D29 | `#print axioms` in the modules, `scripts/classical-free/REP6.txt` |
