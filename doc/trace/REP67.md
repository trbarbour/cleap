# Step REP67 (December 2026): the count of a generated query from its source

Brief `doc/TASK-LEAN-AFTER-811.md`, REP67 (PR 867). Report `doc/reports/REPORT-REP67.md`. Base `01be3ec8`, which has REP35 and REP55 (PR 816).

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `searchAt_ref`, `visit_ref`, `bfs_ref`; D42 | the counts of REP35 to REP55 are about the reference's bits, and a query has its own type | theorems, for every lifted type and program |
| `Agrees` | brief: a source-to-runtime agreement | definition, at every fuel and supply; one proof for each query in the client |
| `Agrees.count`, `count_settled`; D23, D24 | brief: the count without a premise from inspecting the run | theorems, for every place, positive fuel and budget from the source's bound on |
| `Agrees.closed` | the reader of an answer invents no bit | theorem; `orElse_closed` (test) |
| `Agrees.enough`; D12 | the node budget suffices | theorem |
| `equalOpen`, `equalRead` (queries) | brief: carry a last demand explicitly where needed | `equalRead_agrees`, `equal_count`, `open_count` (tests) |
| `selfDiffers`, `twoDiffer` (queries) | brief: sharing against an independent draw | `self_count`, `two_count`, `wrong_source` (tests) |
| `misplaced`, `replaced` (queries) | brief: a deliberately misplaced match | `misplaced_count`, `misplaced_never`, `replaced_count` (tests) |
| `orElse`, `bound` (queries) | brief: closed example, or uniform in a public input | `orElse_agrees`, `orElse_count`, `bound_agrees`, `bound_count` (tests) |
| `wrong_world`, `too_small`, `runs` (tests) | common delivery: broken controls and a check from outside | `Cleap/Tests/REP67Client.lean` |
| Two modules, queries and client | brief: an importing client | `Cleap/Tests/REP67Queries.lean` has no proof and imports nothing of this step |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP67.txt` |
