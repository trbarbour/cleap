# Step REP3 (December 2026): what a projection needs to know about a pair

Brief `doc/TASK-REP3.md` (PR 437). Report `doc/reports/REPORT-REP3.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| The terms `A` and `B`, `whole_agrees`, `whole_steps`, `at_root`, `at_child`, `reached` (tests) | brief, part 1, item 1 | `whole_answers`, `whole_traces`, `whole_events` in `Cleap/Tests/REP3Boundary.lean` |
| `snd_traces`, `sndA_valid`, `sndB_valid`, `no_congruence`, `no_count_congruence` (tests) | brief, part 1, item 2; D24 | the same file |
| The generated queries `qInside`, `qOutside`, `sndInside`, `sndOutside`, `matchInside`, `matchOutside` (tests) | brief, part 1, item 3 | `computed`, `computed_whole` (levels 0 to 2); `outside_shown`, `inside_shown`, `projected_differs` (every level) |
| `expose`, `exposeRef`, `Exposes`, with `mk`, `choice`, `choice2` | brief, part 2 (constructor exposure, the decisions used, the outer choice; the discarded field unforced) | `outside_exposed`, `inside_exposed` |
| `andThen`, `askChoice`, `askGuard`, `Follow` | brief, part 2 (cut, failure, guard and unresolved kept apart) | `follow_bit`, `follow_prod`, `follow_refBit`, `follow_refPair`, `follow_expose`; `spine` |
| `Reads`, `ReadsRef`, `Exposes.consumer` | brief, part 2 (a rule for a generated consumer); one relation because `gSnd`, `gFst`, `p.1` and `p.2` all need it | `gSnd_follows`, `gFst_follows`, `matchOutside_follows`, `sndOutside_follows`, `nested_follows` |
| `Known`, `OpensHoles` | brief, controls (level zero and successor; G17's unknown pair outside the closed theorem) | `unknown_zero`, `unknown_succ`, `threshold` |
| `seen`, `exposes_iff`, `Exposes.whole` | brief, return (weakest premises, the observer for REP5); D33 | `diagonal_agrees`, `diagonal_seen`, `computed_seen`, `one_projection` |
| `SameRun`, `search_sameRun`, `search_level` | brief, part 1, item 3 and part 2 (flags and budgets at every level); D33 | `least_budgets`, `counts`, `match_is_snd` |
| `gSnd_demands`, `gFst_demands`, `outside_demands`, `inside_demands` (tests), by REP1's `generatedReading` | brief, part 2 (demanded places and counts); Q22 | places written by hand in `sites`, `callSites` |
| `twice_mixed`, `correlated` (tests) | brief, controls (shared field and recomputation; diagonal choice) | the same theorems, at every level |
| `ReadsBit`, `if_choice` (tests) | brief, controls (`if`) | `gIf_follows` |
| The import of `Cleap.Bridge.REP3Demand` in `Cleap/Bridge/E9Tests.lean` | J3 of `doc/TASK-E5.md`: every bridge module is seen by the registration check | `#registration_complete` |
| Axioms: `propext`, `Quot.sound` at most | brief, common instructions; L13 | `#print axioms` in the modules, `scripts/classical-free/REP3.txt` |
