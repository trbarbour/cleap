# Step REP36 (December 2026): a node budget that is proved to be enough

Brief `doc/TASK-LEAN-AFTER-654.md`, REP36 (PR 692). Report `doc/reports/REPORT-REP36.md`. Base `790d90cb`.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `full`, `most`, `most_perm`, `most_ge` | brief: a computable upper bound | definitions on lists of numbers; theorems: the order of the list doesn't matter, and no order of asking gives a larger tree |
| `Takes`, `takes_done`, `takes_nodes`, `takes_enough` | brief: rules out a budget cut; failed work is counted; D12 | theorems on the runtime's `bfs` and `searchAt` |
| `sizes`, `rest`, `rest_grows`, `probe_moves` | each step gives an entry to an open choice, posted tests included | theorems |
| `within_takes` | brief: literals, alternatives, sharing and posted tests | theorem for every term within a world, at every fuel |
| `takes_or`, `need`, `need_takes` | an unused branch isn't charged to a path that can't reach it | theorem, for alternatives at the head |
| `nodes`, `nodes_enough`, `nodes_visited`, `count_nodes` | brief: labelled REP31 terms; freshness and settledness stay inputs | theorems; `count_nodes` is REP31's count |
| `takes_ref`, `query_enough`, `queries` | generated queries, with no claim about the generator | six queries, at every fuel |
| `tight`, `order` (tests) | brief: a tight example one node short | `Cleap/Tests/REP36Nodes.lean` |
| `same_work` (test) | brief: many paths with the same result; a small answer count isn't a small budget | 15 nodes for one value and for no answer |
| `refused`, `unread`, `branches` (tests) | brief: a refused guard, a shared choice, an unused branch; bound against observed work | the nodes that the runtime reports |
| `no_fuel` (test) | the two flags are apart | the same budget without fuel |
