# Step REP59 (December 2026): bounds on a count for unknowns of nested types

Brief `doc/TASK-LEAN-AFTER-754.md`, REP59 (PR 811). Report `doc/reports/REPORT-REP59.md`. Base `98aa865e`, which has REP50 (PR 778) and REP51 (PR 786).

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Typed`, `Typed.of_within` | brief: explicit linkage | structure; theorem from REP51's `Within` |
| `mass`, `waiting`, `between` | brief: count intervals for a finite nested world | definitions, with REP51's `size` |
| `valued_between`; D23, D24 | brief: enclosure | theorem, for every budget at one fuel |
| `valued_source`, `source_between` | brief: explicit decoding | theorems; `decodings`, `enclosed`, `lean_counts` (tests) |
| `mass_kids`, `nested` | brief: nesting | theorems |
| `meet_iff`, `waiting_zero`, `size_zero_iff`, `meet_exact` | brief: a cut whose waiting path has no completion | theorems; `hollow_cut`, `hollow_exact`, `saved` (tests) |
| `full`, `size_pos`, `meet_iff_reply` | review: zero width and no cut need a fresh proof with empty types | theorem under `full`; `hollow_full`, `full_reply` (tests) |
| `refused`, `nothing` (tests) | brief: separate positive waiting mass from a nonempty queue | `Cleap/Tests/REP59Nested.lean` |
| `bfsRest`, `measured`, `measured_reply`, `measured_between` | brief: a private traversal, the public reply unchanged | theorems; `same_reply`, `measured_four` (tests) |
| `six`, `alias_rows` (tests) | brief: the six values and an alias | the same file |
| `one_fuel`, `listed_twice`, `wrong_type`, `unread` (tests) | common delivery: broken controls | the same file |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP59.txt` |
