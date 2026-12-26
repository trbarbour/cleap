# Step M94: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-811.md`, M94. Tree: dcb1d358 with `Cleap/Bridge/M94Again.lean`. When this was written `trial.py` had run on its own random systems, and nothing on the streams below.

**The question:** rows are added one at a time, and after each one somebody asks for an order that takes out all unknowns but the first. What does it save to use the old reply, with the test
and the lookup paid for? How many orders would be lost by using failures that may not be used?

## The streams

| Kind | What |
| --- | --- |
| `grow` | each request of step M35's five sets, unchanged (`known`, `fresh`, `unit`, `sparse`, `difference`). It starts with two guards, and the others come one after another |
| `retry` | the same requests, complete at the start. Then five rows, one of each class below, in an order from a fixed seed (94) |

| Class in `retry` | The row that is added |
| --- | --- |
| `repeat` | a guard of the request times 1, 2 or 3 |
| `weaker` | a guard with a constant that is 1 or 2 smaller |
| `sum` | two guards added up |
| `stronger` | a guard with a constant that is 1 or 2 larger |
| `new` | a guard of the next request with as many unknowns, or the first such one |

The classes are equally frequent because I chose them so. Real streams will differ, so the results are given for each class. `grow` has whatever the sets have.

## The ways

All use step M43's search in full with the policy `fewest`, at most 100,000 links, and rows cleaned as in step M78, if nothing else is said.

| Way | After each row |
| --- | --- |
| `scratch` | clean all rows, search |
| `push` | compare the new row with the cleaned ones (`push`), search |
| `idle` | the same, but if nothing changed the old reply stands |
| `none` | as `idle`. Once the only row left can't hold, the reply is "no solution" for the rest of the stream |
| `lookup` | `push`, then look the sorted rows up in a table for the whole set, and search if they aren't there |
| `same` | the cleaner that leaves out only rows with the same coefficients. After a failure no search for the rest of the stream (`same_reuse`) |

**Controls:** `greedy` (`Reach.one`) and `links` (at most 2 links): how often such a reply isn't "an order" although there is one. `inclusion`: how often a failure would have been used
after a row was added, although now there is an order.

Everything runs with at most 200 rows and again with at most 6.

## The measures

1. Replies: `scratch`, `push`, `idle` and `lookup` must agree in each step, `scratch` and `push` in every number. `summary.py` works out again without Lean whether there is an order.
2. Searches made and avoided, for each class. Failures repaired by the next row.
3. Time of the compiled code for each stream, median of five runs with the ways in turn. Against `push`: the sum, and the streams that got slower with how much.

**The rule:** `idle` or `lookup` is recommended for a kind of stream if it takes less time than `push` in all five sets with both limits.

## Changed after the first run

The first program for `idle` and `none` compared a new row twice when it did change something, once in the test and once in `push`. Now one pass does both (`pushNew`). The first run gave
`idle` 0.86 to 1.10 of the time of `push` for `grow` and 0.61 to 0.81 for `retry`. Nothing else was changed.
