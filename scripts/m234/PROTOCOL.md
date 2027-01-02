# Step M234: generated queries with a `match` on a sum whose parts may have no value, fixed before the run

Base: main f6540aed3, which has step M226A. `scripts/m234/measure.py` makes queries with an unknown `x` below an input and a name `y` that may have no value: a number behind a guard, a choice, a `match` with a branch that fails, or `failed`. Then there are one to three matches on sums with `y`: second, first, nested, beside a number, or twice. Half of the sums have a name. Branches use the predecessor or not, match on it again, or fail.

The truth is step M226's loop over all values of each unknown. It knows numbers without an end, and a sum that looks at its first part first. It knows nothing of cases or graphs.

Seen before this was written: two queries by hand, and seed 1 (8 queries, 39 requests, all answered, no fault). Nothing was changed after it but the names of the queries.

1. **Seeds 21 and 22**: 40 queries each, never drawn before. Graph by `#m234_graph`, the table, and then step M225's requests: `#logic_neg_find`, with `(changing := …)` where the requested result isn't there, and `#logic_neg_show`.
2. **Control**: seed 21 once more with step M226's `#m226_graph`.
3. **Old queries**: step M226's seed 16 (40 queries) with both commands. `q16_2` and `q16_34` are the two that step M226A left open.

Three processes at once. No times are taken. The record of seed 1 is not kept, since its queries had other names then.

## Rules

- **No reply may be wrong** by `faults` of step M219.
- **Success**: every query with at most eight cases has an answer to every request. One that stays open is named and explained.
- **Old queries**: a reply may differ from the one with `#m226_graph` only where that one was open.
