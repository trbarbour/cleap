# Step M49: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-654.md`, M49. Tree: 790d90cb with `Cleap/Bridge/M49Turns.lean`. The requests are those of step M40, whose results are known. The program itself hadn't run on any of them when this was written.

**The question:** is it worth trying small boxes for a while before `dive`, if the numbers tried come out of the same budget?

## The ways

A number tried costs 1. A simplex step costs 15 in `dive` and 36 in step M34's finder, the ratios of the times in `REPORT-M40`. The budget is 30,000, which is 2,000 steps of `dive`, and once more a tenth of it.

| Way | What |
| --- | --- |
| `turns-P-T` | boxes for at most P numbers, then `dive` with what is left of the total T. P is 0, 20, 200 or 2,000, and P = 0 is `dive` alone |
| `boxes-T` | boxes alone |
| `splits-S` | step M34's 20 splits, with T/36 steps after step M30's stop |
| `full` | the same with its own limit of 2,000 steps: the baseline of steps M34 and M40, outside the equal budgets |

## The requests

The 3,106 requests of step M34's nine sets and the 800 of step M40's set `far` that step M30's finder leaves open. They are reported apart, since they differ in where solutions are.

## The measures

1. Requests with a result that the original term accepts. Python puts the numbers into the guards as well.
2. By the name of the request: found by boxes alone, by `dive` alone, by both and by neither, and what each prefix gains and loses against `dive`.
3. How often the prefix fails and `dive` follows, and what the failed prefixes cost.
4. How often the numbers differ from those of `dive`, and from those of `full`.
5. Time from the term to the answer of the check, compiled: seven repeats, the order turned round each time, the median for each request. For `splits` and `full` the time of step M30's finder is taken away.
   Medians, tails, and results within 0.01, 0.1, 1 and 10 ms.
6. The three requests that only have numbers from Z3 are checked apart. **They count for no way.**

**The rule, for each set and for the budget of 30,000:** a prefix is worth keeping if it finds at least as many results as `dive` alone, and the time for all requests together is less. Among those that are, the one with
the least time is recommended.

## Changes after this was fixed

Nothing was changed in the program, the ways, the budgets, the requests, the measures or the rule. After the first run the times were taken once more in the same way, to see how far they repeat.
