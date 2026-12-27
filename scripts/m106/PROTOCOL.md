# Step M106: what is measured, fixed before the run on the held-out requests

Brief: `doc/TASK-LEAN-AFTER-928.md`, M106. Tree: aa683e36 with `Cleap/Bridge/M106Order.lean`. Before this was written, everything had run once on requests of seed 1. That trial gave
the hypotheses below. No request of seed 1060 had been made.

**The question:** is it better to try the greatest common divisor of a row first, to divide the guards by it before the search, or to go through the divisors as step M46 does?

## The ways

All have 8 rounds, 1,000 simplex steps and 60 facts, and pay for each division from one allowance of 10, 100 or 1,000.

| Way | What |
| --- | --- |
| `old` | step M46's finder |
| `scan` | the same order, but each divisor of a fact in one round only |
| `row` | fact by fact, the common divisor and then the others |
| `front` | the common divisors of all new facts, and then the others |
| `wait` | as `front`, but the others wait as long as a common divisor gives a new fact |
| `divided` | the guards divided by their common divisors (step M56), which is paid for, and then `scan` |
| `both` | the guards divided, and then `wait` |

## The requests

2 to 4 unknowns, 3 to 6 guards, up to two of them equations (two rows). `cases.py DIR 1060`.

| Set | Coefficients | Size |
| --- | --- | ---: |
| `small` | up to 5 | 6,000 |
| `modest` | as `small`, each row times 1 to 12, with a constant that keeps its whole solutions | 4,000 |
| `factor` | the same with 2 to 500 | 3,000 |
| `large` | up to 500, and no row has a common divisor | 3,000 |
| `mixed` | as `factor`, with one or two rows as in `large` among them | 3,000 |

Beside them the family `k ≤ d (t - a - b) ≤ d - 1` of the brief, for k = 0, 1, d and d + 1 and 13 numbers d from 2 to 10¹⁰⁰.

## The measures

1. Replies. Every derivation is worked out again without Lean from the original rows, and every point is put into them. No two ways may contradict each other.
2. Answers lost and gained against `scan`, for each allowance, exclusions and points apart.
3. Divisors, simplex steps, and the time of the compiled search: the median of three runs of each request, the second in the reverse order.
4. Instructions (`valgrind --tool=cachegrind`) of `old`, `scan`, `wait` and `divided` with the allowance 1,000 on the first 1,000 requests of `small` and the first 300 of `large`, less those of an
   empty file. `large` shows the price where nothing can be gained.

## The rules

- **An order is better than `scan`** if, with each allowance, it gains at least five times as many answers in the five sets together as it loses, and loses no exclusion in `small`.
- **Recommended** is the one of these with the most answers at 1,000. Where the difference is under 0.5% of the answers, it is the one with fewer divisors.

**Expected from the trial:** `divided` first, then `wait`, `front`, `row`, `scan`. `both` like `divided`. `old` and `scan` the same answers.
