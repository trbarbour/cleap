# Protocol of step M85

The sets, the limits and the expected counts were fixed before the runs. After a trial with 20 requests, before the comparison: the model counted the constant of each
row among the entries. It has no call of its own in the compiled program, so it was taken out of the count. After the first comparison: the C compiler puts `start`
into step M30's rounds, so the loop inside it is counted, which runs once in each `start`. No other rule changed.

| Set | Requests | Seed | For |
| --- | ---: | ---: | --- |
| `small` | 400 | 85 | calls, request by request |
| `tens` | 200 | 8585 | the same with coefficients up to 60, for stops at the allowance for divisors |
| `held` | 3,000 | 8500 | times and totals |

**Calls.** `callgrind` watches the compiled program, without a change to source or emitted code, and writes a file at each call of `mark`, which comes before and after
each search. `counts.py` compares the calls of the functions behind the eight counts with the model, request by request. Expected: for steps M63 and M75 the
bill, and for step M51 the bill and its first part once more. The run fails if one request differs.

**Limits.** 60 facts and all divisors for the three finders. For step M63 also 20 divisors for each part, 6 facts, 1 round, 6 simplex steps, and 3 lines of archive.

**Times.** Five runs of each finder in alternating order, one at a time, on a machine with nothing else to do. The median of the five for each request. The clock of this container varies by up to
40% for equal work (step M83), so only ratios within a run and wide differences count.
