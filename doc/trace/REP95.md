# Step REP95 (December 2026): no table for six fields or more lacks a tail of three fields

Brief `doc/TASK-LEAN-AFTER-976.md`, REP95 (PR 1017). Report `doc/reports/REPORT-REP95.md`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `contexts`, `contexts_sound` | demands of the absent tail have two words, which step REP72's search doesn't allow | theorem: no table is left out |
| `walk`, `Fits`, `walk_sound` | brief: a checked exclusion; the certificate must not be trusted | theorem, for every certificate |
| `closed`, `closed_of`, `closed_sound` | the search in parts, so that modules are checked at the same time | theorems |
| `OneMore.surplus`, `OneMore.extra_eq` | brief: use REP71, 327 distinct tails with the empty one | theorems |
| `Surplus.within` | the result for more than six fields | theorem |
| `Surplus.mirror`, `label`, `six_of`, `named`, `Normal`, `normal_of` | brief: normalise names | theorems |
| `starts`, `easy`, `hard`, `middle`, `easy_closed`, `first_half`, `second_half` | the finite part | in the kernel |
| `not_three`, `at_least_four`, `fields_four`, `missing_four` | brief: a missing nonempty extra of length three | theorems |
| `four`, `five`, `six`, `exactly` | which lengths are possible | tables checked in the kernel, theorem |
| `five_cyclic`, `five_forward`, `not_for_five` | brief: record which pair orientations extend | in the kernel; counts in `scripts/rep95/check.py` |
| `present_three` | brief: a present extra as a control | theorem, by REP71 and REP74's six tables |
| `lost`, `left_out`, `open_demand`, `third`, `second`, `both_ways` | adverse controls | in the kernel |
| `scripts/rep95/check.py` | an independent check from the definitions | finite check |
| `scripts/rep95/certificate.rs` | the certificates can be made again | output equals `Cleap/Tests/REP95Data.lean` |
| `Audit/examples/Cleap.*.REP95*.entry` | E4, I10.3: every module has one category; nothing in the library uses the study | `lake exe inventory` |
| Axioms: `propext`, `Quot.sound` at most | common rules; L13 | `#print axioms` in the tests, `scripts/classical-free/REP95.txt` |
