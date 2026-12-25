# Step REP21 (December 2026): a piece run at each use, in a fixed environment

Brief `doc/TASK-LEAN-AFTER-526.md`, REP21 (PR 554). Report `doc/reports/REPORT-REP21.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `code_fixed`, `fixed_bits_all` | brief: a bit-valued piece run afresh at each use in REP18's fixed environment; Q22; beyond two calls | theorems, for any client of C6's language |
| `fixed_all_iff`, `shared_iff_code` | the same, with REP18's sharing clients; results of any type | theorems |
| `outcome`, `Agree` (REP5) | brief: compare value, ordered events, leftovers and waits | runs of `woven` in `Cleap/Tests/REP21Calls.lean` |
| `Runs`, `Runs.ready`, `Reach` | brief: a simulation that keeps the environment's decisions and freshens private choices; D33 | `Runs.sim` |
| `known_anyway` | `x` known in one program and untouched in the other | `untouched_is_known` (test) |
| `Link`, `Link.sim`, `inPair` | the piece with the shared `x`, and with one of its own | used by `Runs.sim` |
| `tr_two`, `Twin`, `copy_move`, `Grown` | D7, D8 (identities apart from places): a run compared with its counterpart numbered elsewhere | `Link.sim`, `Reach.at_run` |
| `histories` (test) | brief: different histories yielding the same bit | `Cleap/Tests/REP21Calls.lean` |
| `woven`, `twice_is_not_enough`, `none_to_spare` (tests) | brief: two calls interleaved with reads of the bit; separating clients | the same file |
| The import of `Cleap.Bridge.REP21Code` in `Cleap/Bridge/E9Tests.lean` | J3 of `doc/TASK-E5.md`: every bridge module is seen by the registration check | `#registration_complete` |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP21.txt` |
