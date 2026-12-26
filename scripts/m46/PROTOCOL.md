# Step M46: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-654.md`, M46. Tree: 790d90cb with `Cleap/Bridge/M46Allow.lean`. Nothing had been run on any request when this was written.

**The question:** what does an allowance for divisors cost in lost answers, and what does it save in time, memory and size of numbers?

## The ways

| Way | What |
| --- | --- |
| `old` | step M30's finder: 8 rounds, 1,000 simplex steps, 60 facts |
| `0`, `100`, `1000`, `10000` | the finder of this step with the same three limits and that allowance. 10,000 is its default |

## The requests

| Set | What | Size |
| --- | --- | ---: |
| `m33` | the six generated files of step M33 (`scripts/m33/cases.py`), each equation as two guards | 10,162 |
| `m45` | the systems of step M45, each for any result | 4,345 |
| `parts` | the rows of the first four cases of each search of step M45, as its search hands them to the finder | 9,449 |
| `thousands` | 1,000 systems with 2 to 4 unknowns, 3 to 6 guards, coefficients up to 5,000 and constants up to 20,000 | 1,000 |
| `scaled` | the first 300 systems of step M33's `equalities`, each guard multiplied by a number from 2 to 500. **They have the solutions of the systems they come from**, and need large divisors | 300 |

The sizes of the first three follow from those steps. `m33`, `m45` and `parts` have small coefficients and are the controls. The last two are there to show losses.

Beside them the family `2c·a = 2c·b + c`, which has no solution, for c = 1, 10, 100 and so on to 10⁶, and one system with a coefficient of 10⁹. `old` runs on the family only up to
c = 10⁴. **It isn't run on the larger ones**, which are known to use up the memory.

## The measures

1. Replies, and for a stop its reason. Every derivation and every point is checked again without Lean. No two ways may contradict each other.
2. Lost answers: requests that `old` answers and an allowance doesn't. Also answers that are different, and answers gained.
3. The divisors tried. For `old` their number is the need, taken from a run with an allowance of 10⁹ on the sets.
4. Time of the compiled search: three runs of each way, the second in the reverse order; the median for each request. Over requests the median, 95%, 99% and the most.
5. The largest number in the tables of the simplex method and in the facts, in bits, from a second program whose replies must be the same.
6. For the family, one process for each request and way, with 4 GB of memory and 60 seconds: wall time and peak memory.

**The rule:** an allowance is good enough as a default if it loses no answer on `m33`, `m45` and `parts`. Of the four, the smallest such one is recommended.

## Changes after this was fixed

The requests, the limits, the allowances, the measures and the rule haven't changed. After the first run the default became 1,000, for the reasons in `doc/reports/REPORT-M46.md`, section 4,
and `keep_full` was added, which changes no program. The proofs were rewritten without the axiom of choice.
