# Step REP16 (December 2026): how small the tests for a nested product can be

Brief `doc/TASK-LEAN-PARALLEL-501.md`, REP16 (PR 501). Report `doc/reports/REPORT-REP16.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Pos.over` | brief, item 1 (a constructor and its descendants) | the two deletion theorems |
| `Reads`, `readFields`, `reads_fst`, `reads_snd` | brief, item 3 (the deletions below the outer pair, at any depth) | `demand_known_over`, `demand_starts` |
| `demand_known_over`, `asked_early` | brief, item 1 (a descendant was already demanded) and item 3 (reconstruction) | instances in `Cleap/Tests/REP16Cases.lean` |
| `demand_starts`, `asked_late` | brief, item 1 (a descendant is demanded later) and item 3 (reconstruction) | instances in `Cleap/Tests/REP16Cases.lean` |
| `asked_waits` | brief, item 1 (the prefix observation that a wait needs) | `gap_fails` and the example after it (test) |
| `tightFrom`, `tight`, `Loose`, `loose_of_tightFrom` | brief, item 3 (the reduced family) | `smaller`, `sequences` (tests) |
| `Loose.asked`, `tight_tested`, `tight_iff`, `tightTests_iff` | brief, item 3 (both directions); D24; Q22 | `distinct_named` (test) uses it |
| `number`, `sequences` (tests) | brief, items 1 and 4 (325, 65, 23) | `Cleap/Tests/REP16Cases.lean` |
| `gap_fails` (test) | brief, item 3 (a deletion that fails, with its terms and its test) | the same |
| `siblings_table`, `shared_table`, `inside_table`, `distinct_named`, `unused_table`, `unused_events`, `own_choice` (tests) | brief, item 2 (siblings, a shared coin, coins at one place, an unused field, the client's own choice) | the same |
| `reading`, `same`, `passes`, `fails` (tests) | brief, item 2 (full outcomes); a kernel check that is fast enough | `agree_of_passes`, `not_agree_of_fails` |
| `rows`, `rows_checked`, `rows_cover`, `needed`, `no_part` (tests) | brief, item 3 (separate evidence for each necessity claim) | `Cleap/Tests/REP16Needed.lean` |
| `scripts/rep16/enumerate.lean` | brief, item 4 (enumerator, counts, next depth) | report, sections 6 and 7 |
| The import of `Cleap.Bridge.REP16Nested` in `Cleap/Bridge/E9Tests.lean` | J3 of `doc/TASK-E5.md`: every bridge module is seen by the registration check | `#registration_complete` |
| Axioms: `propext`, `Quot.sound` at most | common brief; L13 | `#print axioms` in the tests, `scripts/classical-free/REP16.txt` |
