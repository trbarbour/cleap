# Step M226: generated queries with a `match` on numbers, fixed before the run

Base: main ab819a023 with step M225 (PR 1769). `scripts/m226/measure.py` makes queries with one or two unknown numbers below an input, a name with a value, and up to four matches: on unknowns, inputs, names, predecessors and sums. Branches have guards, unknowns of their own, other matches, or `failed`. The names of predecessors are used again on purpose.

The truth is a loop over all values of each unknown. It knows numbers without an end (`succ` of something without a value), since a `match` looks at one successor only. It knows nothing of cases, of the guard for a predecessor, or of graphs.

Seen before this was written: the queries by hand in `Cleap/Tests/M226Tests.lean`; seed 1 (6 queries, 34 requests), where 12 requests stayed open at first and `M226Front` and the names for the parts of a sum were added for them; then seed 12 (40 queries, 196 requests, no fault; open only for the one query with more than eight cases).

1. **Seeds 13 and 14**: 40 queries each, never drawn before.
2. `#m226_graph` makes the graph, and `#logic_neg_table` (`guardAtom`, `letFree`, `guardsClash`, `alternatives`) the table. Each request is asked of `#logic_neg_find`, with `(changing := …)` where the requested result isn't there, and of `#logic_neg_show`.
3. **Control**: seed 13 once more with the public `#logic_graph`, whose body is the query as it was written.
4. Three processes at once. No times are taken: the same commands search and check, and there is no older answer to compare with.

## Rules

- **No reply may be wrong** by `faults` of step M219: a result that isn't one, "no result" where there is one, a number that isn't enough or isn't the nearest.
- **Success**: every query with at most eight cases gets its graph and table, and `#logic_neg_find` answers every request about it. A request that stays open is named.
- What the table answers alone is only counted. An error is counted apart, with its text.
