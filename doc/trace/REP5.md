# Step REP5 (December 2026): which observations suffice for a language of clients

Brief `doc/TASK-REP5.md`, `doc/TASK-LEAN-AFTER-451.md` (PR 452). Report `doc/reports/REPORT-REP5.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `keeps_iff`, `keeps_of_labels`, `crossed_inverse`, `natural`, `crossed_fails` (tests) | brief, REP5.1 (any conversion, the distinguishing labels, the crossed map) | `Cleap/Tests/REP5Calibration.lean`, no axioms |
| `outcome`, `Agree` | brief, REP5.2, items 1 and 3 (what a result records; demanded events, alternatives, places); D24 | `Agree.valid`, `Agree.events`; the examples in `Cleap/Tests/REP5Independent.lean` |
| `Client`, `comp`, `plug` | brief, REP5.2, item 1 (typed grammar, composition), and the amendment (constructor test, the constant that ignores the hole) | `Client.plug_comp`, `constants` |
| `Spot`, `spots`, `Basis`, `client_iff`, `client_bits`, `seen_bits` | brief, REP5.2, item 2 (a basis stated apart, sufficiency by induction, necessity by instances) | `spots_all`; `diagonal_grammars` |
| `run_plug`, `sameFor_iff`, `run_shared`, `outcome_iff` | brief, REP5.2, item 4 (tied to C6's evaluator by proved equations) | used by every theorem on `Agree` |
| `seen_not_definable`, `diagonal_clients` (tests) | the amendment (can each consumer be expressed in C6); REP3's `diagonal_agrees`, `diagonal_seen` | `Cleap/Tests/REP5Regressions.lean` |
| `Leaf`, `demand`, `Ends`, `SimVal`, `tr_sim` | brief, REP5.3 (every client, by induction); D33 | `shared_clients`, `code_clients` |
| `Free`, `Fits`, `PlacedRow`, `fits_of_placed`, `Frame` | brief, REP5.2, item 3 (fresh places of a context stay apart from the hole's; identities apart from places); D7, D8 | the frames in `shared_clients` and `code_clients` |
| `tr_local`, `LookOn`, `Beside` | brief, REP5.3 (restriction of a partial map, only as needed) | `Frame.sim` |
| `tup`, `tests`, `tests_iff`, `bits_iff` | brief, REP5.3 (sharing, repeated runs, both orders of demand); Q22 | `how_many`; `needs_fst`, `needs_snd`, `needs_whole`, `needs_backward` |
| `first_basis_fails`, `first_basis_fails_code` (tests) | brief, REP5.3 (a separating context and the extra observation) | the same file |
| `agree_of_bound` | brief, REP5.2, item 3 (executable model) | every `Agree` in the tests |
| `row_AB`, `row_shared`, `row_equal`, `row_mutant`, `row_exchanged`, `row_order`, `cut_flag`, `budget_flag` (tests) | brief, the table of regressions, by strength of observation | `Cleap/Tests/REP5Regressions.lean` |
| `scripts/rep5/enumerate.lean` | brief, REP5.3 (a bounded sample, its order and criterion) | report, section 7 |
| The import of `Cleap.Bridge.REP5Basis` in `Cleap/Bridge/E9Tests.lean` | J3 of `doc/TASK-E5.md`: every bridge module is seen by the registration check | `#registration_complete` |
| Axioms: `propext`, `Quot.sound` at most | brief, common instructions; L13 | `#print axioms` in the tests, `scripts/classical-free/REP5.txt` |
