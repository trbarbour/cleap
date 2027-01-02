# Step M225: generated queries through the ordinary commands, fixed before the run

Base: main ab819a023. The queries, requests and truth are those of `scripts/m219/measure.py`: one or two `Bool` unknowns, a name with a `match` and often with unknowns of its own, guards in branches, and names used again. The truth is a loop over all values. It doesn't know of alternatives or graphs.

Seen before this was written: eight queries by hand (`Cleap/Tests/M225Tests.lean` has them), and seed 1 (6 queries, 26 requests, no fault), with which the program was tried. There the table had no answer for a sum of three names.

1. **Seed 3**, which step M219 kept for its verdict: 40 queries and their requests. **Seed 4**: 24 new ones, never drawn before.
2. Each query is written without parameters, with `n` and `m` as its first two unknowns. `#m225_graph` makes its graph, and `#logic_neg_table` (`guardAtom`, `letFree`, `guardsClash`, `alternatives`) its table.
3. Each request is asked of `#logic_neg_find`, with `(changing := …)` where step M219 had it, and of `#logic_neg_show`, where the table answers alone.
4. Three processes at once. No times are taken, since there is nothing to compare them with.

## Rules

- **No reply may be wrong** by `faults` of step M219: a result that isn't one, "no result" where there is one, a number that isn't enough or isn't the nearest.
- **Success**: every query with at most eight alternatives gets its graph and table, and `#logic_neg_find` answers every request about it.
- What the table answers alone is only counted. An error is counted apart, with its text.
- On seed 3 each reply of the command is also compared with the one that `#m219_find` gave, by its kind. A request with an answer there and none here is named.
