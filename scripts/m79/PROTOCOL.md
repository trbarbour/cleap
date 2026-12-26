# Step M79: what is measured, fixed before an unseen request was drawn

Brief: `doc/TASK-LEAN-AFTER-754.md`, M79. Tree: ebae4568 with `Cleap/Bridge/M79Fresh.lean`.

**The question:** the searches of steps M49 and M62 begin with small boxes, each inside the next, and go on with `dive`. Is work repeated, and does it pay to leave it out?

**The ceiling, known before:** a prefix has 200 units, and a simplex step costs 15. If all of a prefix in vain were repeated work, 13 steps of `dive` out of about 2,000 could be saved.

## Training

8,734 requests that step M30's finder leaves open: the ten sets of steps M30, M34 and M40, the five training sets of step M62, and its sets `middle`, `steep` and `equation`. On them the form of the
exclusion was chosen. The first one built a narrower copy of each row, and the boxes alone took 29% longer with it. The second one goes through the rows without a copy, and is the one that is
measured here.

| Alone | Units | Milliseconds |
| --- | ---: | ---: |
| old boxes | 200 | 288 |
| new boxes | 200 | 326 |
| new boxes | 180 | 305 |

So **164 units in the new boxes take as long as 200 in the old ones** (a straight line through the last two). That is `equal`.

## The ways

The budget is 30,000, a step of `dive` costs 15, and there are at most 20 splits.

| Way | What |
| --- | --- |
| `dive` | no boxes |
| `old-200`, `old-2000` | step M62's plan with 200 (its recommendation) or 2,000 units in the boxes, then `dive` |
| `new-200`, `new-2000` | **equal work**: the same with the new boxes |
| `new-equal` | **equal time**: 164 units in the new boxes, then `dive` |
| `old-last`, `new-last` | 1,500 steps of `dive`, then the boxes with all that is left |
| `old-alone`, `new-alone`, `equal-alone` | the boxes with 200, 200 and 164 units and nothing after them |

## The unseen requests

New seeds. `close`, `between`, `remote`: 3 to 5 unknowns and constants up to 10 and 40, 150 and 500, 2,000 and 5,000. `more`: 6 or 7 unknowns. `large`: coefficients up to 25. `equal`: one equation.
`edge`: a known solution whose largest number is the last one in a box or the first one after it. `cases.py` has the counts.

## The measures

1. `look`: the units of the old boxes, how many of them go to numbers for the first unknowns that a smaller box had too, the complete points tested, and how many of these were refused.
2. Results, units and steps for each way. `summary.py` puts all numbers into the guards, and checks what is proved: where the old boxes find numbers, the new ones find the same with no more units.
3. Results gained and lost against the old way with the same plan, by name; other numbers.
4. Time from the term to the checked result, median of 5, every second run with the ways in reverse order; the tail; and the requests that no way answers.

**The rule:** the new boxes are recommended if `new-200` or `new-equal` loses no result against `old-200` over all unseen sets, saves at least 5% of the time in all, and costs in no set more than 10%.
