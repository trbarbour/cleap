# Step REP40 (December 2026): labels for each call of a definition

Brief `doc/TASK-LEAN-AFTER-692.md`, REP40 (PR 726). Report `doc/reports/REPORT-REP40.md`. Base `7377f536`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Call` | brief: REP31's model with one closed, nonrecursive, reusable definition; a small grammar in which every invocation can be identified | definition: the definition is a `Src 0`, which has no calls, and each call is one labelled place |
| `Call.lift` | brief: names from the invocation; Q22 | definition; `generated` (test) ties it to three generated queries |
| `calls_apart`, `own_apart` | brief: disjoint name spaces for call sites | theorems |
| `Src.place`, `split`, `inside`, `Call.expand` | brief: a translation to the existing labelled terms | definitions |
| `Call.lift_expand`, `Call.world_expand` | the written-out program is the same term in the same world | theorems, for every fuel and supply |
| `Call.outcomes`, `Call.outcomes_expand` | brief: relate outcomes; D23 | theorem: the same list of results |
| `Call.Fresh`, `Call.draws_expand`, `Call.expand_fresh`, `Call.world_nodup` | the labels that must differ | decidable on the source; theorems |
| `Call.lift_linked`, `Call.count_ways` | REP31's count for programs with calls; D24 | theorems on `KicsLean.searchAt` |
| `Call.two_calls`, `Call.twice_differ`, `independent`, `loaded_count`, `guarded` (tests) | brief: a proof for two calls; independent calls | theorems for every definition; numbers |
| `Call.one_call`, `Call.once_differ`, `shared` (test) | brief: a proof for one shared call read twice | theorems for every definition; numbers |
| `Call.reuse_is_sharing`, `Call.reuse_differ`, `reused` (test) | brief: accidental reuse of a label | theorems for every definition; numbers |
| `Call.unchosen_same`, `Call.unchosen_world`, `Call.unchosen_ways`, `unchosen`, `dead` (tests) | brief: a call inside an unchosen branch; names apart from decisions | theorems; the entries of each path |
| `exclusive`, `draw_and_call`, `pasted`, `no_room`, `bad_definition` (tests) | naming schemes at their limits | `Cleap/Tests/REP40Uses.lean` |
| `nested`, `recursion` (tests) | brief: why recursion would need more | the same file; report, section 5 |
| `unread`, `too_few` (tests) | the premises that are left | the same file |
| `Audit/pins/*/Cleap.Tests.REP40Uses.pin` | I2: pins for the generated queries of the test | `lake exe coverage` |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP40.txt` |
