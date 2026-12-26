# Step REP64 (December 2026): the count of every program with calls, after a last demand

Brief `doc/TASK-LEAN-AFTER-811.md`, REP64 (PR 867). Report `doc/reports/REPORT-REP64.md`. Base `01be3ec8`, which has REP55 (PR 816) and REP56 (PR 819).

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `Body.read`, `Call.read` | brief: remove settledness by demanding the bit once | definitions, one match around the program; `read_settled` |
| `Body.read_outcomes`, `read_ways`, `read_world` | the demand changes no result and no world | theorems |
| `Body.count_read`; D23, D24 | brief: source counts at positive fuel | theorem, for every place and first label |
| `Body.enough_read`, `nodes_read`, `opens_nodes`; D12 | brief: an explicit bound from the original texts | theorems; `head_calls` (test) shows that the bound is tight and the one of the changed text isn't |
| `Body.count_halves` | the same count without the longer search | theorem; `split_after` (test) |
| `Src.inner`, `inner_draws`, `inner_need`, `inner_lift` | the device for labels that aren't given out in one pass | theorems |
| `Call.enough_read`, `Call.count_read`; Q22 | brief: dynamic names | theorems; `call_names`, `one_place` (tests) |
| `callee`, `shared_two`, `dead_calls`, `head_calls`, `nested_rows` (tests) | brief: unread callee result, dead call, shared result, two executions | `Cleap/Tests/REP64Calls.lean` |
| `wrong_world` (test) | brief: dynamic and static names, a mismatched world | the same file |
| `no_fuel`, `observed`, `misplaced` (tests) | common delivery: broken controls | the same file |
| Axioms: `propext`, `Quot.sound` at most | common delivery; L13 | `#print axioms` in the tests, `scripts/classical-free/REP64.txt` |
