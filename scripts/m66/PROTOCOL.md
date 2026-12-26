# Step M66: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-726.md`, M66. Tree: cf83846a with `Cleap/Bridge/M66Width.lean` and `M66Find.lean`. When this was written the finder had run on the
three small systems of `M30Tests` and on one system of the family `2c·a = 2c·b + c`, and on no request below.

**The questions:** how close is the estimate to the longest number that a sum really makes? Which answers does a limit cost? What does estimating cost in time?

## The ways

| Way | What |
| --- | --- |
| `old` | step M46's finder: 8 rounds, 1,000 simplex steps, 60 facts, 1,000 divisors |
| `4`, `8`, `16`, `32`, `64`, `128` | the finder of this step with the same limits and that many bits for each sum. 64 is its default |
| `open` | the same with 10⁹ bits. By `find_same` it must be `old` |

## The requests

The five sets of step M46 (`scripts/m46/cases.py`), 25,256 requests, and two new ones with long numbers:

| Set | What | Size |
| --- | --- | ---: |
| `long` | systems with 2 to 4 unknowns and 3 to 6 guards, with coefficients of up to 40 bits and constants of up to 45 | 500 |
| `stretched` | the first 500 systems of step M33's `equalities`, each guard multiplied by a number of up to 60 bits. They keep their solutions | 500 |

`m33`, `m45` and `parts` have small numbers and are the controls.

## The measures

1. Replies and the reason of a stop. Every derivation and point is checked again without Lean. No two ways may contradict each other.
2. Answers lost and gained against `old`, for each limit.
3. For each sum of an `open` run: the estimate, the longest number that is really made (`formed`), and the row that is left after the division, all in bits. Also the longest number in the simplex table that the sum comes from. A second program with its own copy of the loops does this, and its replies must be those of `old`.
4. Time of the compiled search, `old` against `64` and `open`: three runs, the second in the reverse order; the median for each request.

**The rule:** a limit is good enough as a default if it loses no answer on the three controls and on `thousands` and `scaled`. Of the six, the smallest such one is recommended.
