# Step M76: what is measured, fixed before the runs with limits were compared

Brief: `doc/TASK-LEAN-AFTER-754.md`, M76. Tree: ebae4568 with `Cleap/Bridge/M76Loop.lean`. Before this was written I had looked at the sizes of `m33`, `m45`, `scaled` and `constants`, and had searched the
runs with small limits for a restart that is refused. No answers and no times had been compared.

**The questions:** what does the check of the starting tables stop, which answers does that cost, and what time?

## The ways

`old` is step M30's finder, `m57-D` step M57's with D binary digits, and `m76-D` this step's. D is 64 or 128, as the brief asks. All have step M30's limits for rounds, steps and facts.

## The requests

| Set | What |
| --- | --- |
| `m33`, `m45`, `thousands`, `scaled` | step M57's sets: 15,807 requests. No guard has a number of more than 15 digits, so no first table can be refused |
| `constants` | 1,400 new systems with 2 to 4 unknowns, coefficients up to 9 and constants of up to 32, 60, 64, 66, 120, 128 or 130 digits (seed 7601). Here a table can be over the limit |
| `long` | step M57's 320 systems for the simplex method alone, with 4 to 16 unknowns and coefficients of 8 to 512 digits. Only the first phase of one round |

## The measures

1. `sizes`: the digits of the first starting table and of the later ones, the largest bound of an operation, the longest number in a table and in an operation, all from a run without a limit.
2. A limit must halt a request exactly if the first table, a later one or a bound is over it, and else give the old reply with the same evidence and work. The halts by their reason.
3. Answers of step M57 that are lost with the same limit.
4. For exclusions, the longest number in the lines of the derivation and the longest product in its sums. These are made outside the limit.
5. Compiled time on all sets but `thousands`: five runs of each way, every second one in the reverse order, the median for each request. `thousands` runs once and isn't timed, because the divisors take nearly all of it.

**The rule:** the check of the starting tables is recommended if it loses no answer on step M57's sets with the limit 128, and costs at most 5% of step M57's time on `m33` and `m45` together.

## Changes after this was fixed

None.
