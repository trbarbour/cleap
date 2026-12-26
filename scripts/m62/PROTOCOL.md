# Step M62: what is measured, fixed before an unseen request was drawn

Brief: `doc/TASK-LEAN-AFTER-692.md`, M62. Tree: 7377f536 with `Cleap/Bridge/M62Choose.lean`.

**The question:** can a cheap look at the rows tell whether step M40's boxes or its search `dive` should go first, and is that better than a fixed order?

## Training

The rule was made with 6,251 requests that step M30's finder leaves open: 3,906 from the ten sets of steps M34 and M40, and 2,345 from 15,000 new systems with 3 to 5 unknowns,
4 to 7 guards, coefficients up to 5, and constants up to 30, 100, 300, 1,000 and 3,000 (seeds 6210 to 6214). Each search ran alone, and the plans were worked out from that.

| What | Results | Milliseconds |
| --- | ---: | ---: |
| `dive` alone | 6,179 | 1,255 |
| 20 numbers in the boxes, then `dive` | 6,185 | 1,048 |
| 200 | 6,197 | 922 |
| 2,000 | 6,211 | 1,432 |
| 1,500 steps of `dive`, then the boxes | 6,217 | 1,393 |
| near by `constant` at 40: 2,000 numbers, otherwise 20 | 6,211 | 807 |
| near by `ratio` at 8, the same | 6,211 | 805 |
| near by `reach` at 8, the same | 6,211 | 801 |
| `reach` at 8, and 1,500 steps of `dive` first where it is far | 6,213 | 890 |
| the best plan for each request, known afterwards | 6,217 | 667 |

The limits 3 to 1,000 were tried for each feature, and are flat around the chosen ones.

## The ways

The budget is 30,000, a step of `dive` costs 15, the look costs 2, and there are at most 20 splits.

| Way | What |
| --- | --- |
| `boxes-0`, `boxes-20`, `boxes-200`, `boxes-2000` | a fixed order: that many numbers in the boxes first, then `dive` |
| `dive-1500` | a fixed order: 1,500 steps of `dive` first, then the boxes |
| `constant-40`, `ratio-8`, `reach-8` | near: 2,000 numbers in the boxes first; far: 20 |
| `reach-8-dive` | near: the same; far: 1,500 steps of `dive` first, then the boxes |

## The unseen requests

Only those that step M30 leaves open count. New seeds, and shapes that the training doesn't have:

| Set | What | Systems |
| --- | --- | ---: |
| `middle` | as in the training, with constants up to 60, 200 and 600 | 6,000 |
| `base` | constants up to 30 and up to 1,000 | 4,000 |
| `rows` | the systems of `base`, each guard multiplied by its own factor from 2 to 60 | 4,000 |
| `whole` | the systems of `base`, all guards multiplied by 100 | 4,000 |
| `steep` | coefficients up to 20 and constants up to 200 | 4,000 |
| `sparse` | 6 unknowns, one equation and 4 or 5 guards through a point with one or two numbers from 10 to 200, the others 0 | 2,000 |
| `equation` | 3 or 4 unknowns, one equation, constants up to 10: the shape where step M34 found most requests without a result | 4,000 |

## The measures

1. For each way: results, numbers tried, steps, and whose the numbers are. `summary.py` puts all numbers into the guards of the file, and works out the plan of each request again.
2. Time from the term to the checked result, the look included: median of 5 runs for each request, every second one with the ways in reverse order.
3. Against `boxes-200`, which step M49 proposed: results gained and lost by name, changed numbers, time saved, and the tail (99%, most, and the largest loss for one request).
4. How often a feature gives another plan after scaling.
5. Requests that no way answers: the time spent on them. They are open. Nothing here says that they have no result.

**The rule:** choosing is recommended if one of the four ways that choose loses at most one result in 1,000 against `boxes-200` over all unseen sets, and saves at least 5% of the time in all and
in no set costs more than 10%. Among several the quickest is taken. Otherwise the fixed order stays.
