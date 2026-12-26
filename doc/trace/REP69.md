# Step REP69 (December 2026): a count that stops when nothing is left to count

Brief `doc/TASK-LEAN-AFTER-811.md`, REP69 (PR 867). Report `doc/reports/REPORT-REP69.md`. Base `dcb1d358`, which has REP59 (PR 837).

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `count`, `go`, `State.move` | brief: a private client that stops when the waiting mass vanishes | definitions; `count_first`: the first such moment |
| `Ok`, `move_ok`, `go_follows` | the client's books agree with the runtime's queue | invariant, proved for every step |
| `count_reply`; D12 | brief: preserve the raw cut flag | theorem: the reply is `searchAt` for the budget that was used |
| `Count.exact` | "exact" and "cut" are two answers | definition, apart from the reply; `hollow_rows` (test) has both |
| `count_exact`; D23, D24 | brief: exact at fixed fuel under the path and reader assumptions | theorem from REP59's `meet_exact` |
| `count_more` | brief: invariance for larger budgets | theorem, without those assumptions |
| `nothing_new`; `answers_missing`, `hollow_covered` (tests) | brief: a client that wants the answers may have to continue | theorem on what a longer search can't find; tests of what it finds |
| `looksAt`, `looks`, `count_sizes`, `count_looks` | brief: charge the cost of computing mass | theorems; `costs`, `idle_cost` (tests) |
| `count_full` | when there is no gain | theorem; `no_gain` (test) |
| `hollow_exact`, `below_rows` (tests) | brief: an empty nested type | `Cleap/Tests/REP69Client.lean` |
| `sibling_rows`, `sibling_exact` (tests) | brief: a positive sibling | the same file |
| `fuels` (test) | brief: a fuel change | the same file |
| `without_y`, `without_y_untyped`, `without_y_unseen`, `without_x`, `without_idle` (tests) | brief: an incorrectly omitted world entry | the same file |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP69.txt` |
