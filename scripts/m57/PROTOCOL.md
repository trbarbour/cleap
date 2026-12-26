# Step M57: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-692.md`, M57. Tree: 7377f536 with `Cleap/Bridge/M57Bits.lean`. No generated request had been run with it when this was written, only the hand-made ones of `M57Tests`.
From step M46's report I knew the longest numbers in the tables of sets that are drawn like the first four here (29 to 65 digits). No figure of that step is used below.

**The questions:** how far is the bound from the numbers that are really made? What does a limit cost in answers, and the check in time? How do the numbers grow over many steps?

## The ways

| Way | What |
| --- | --- |
| `old` | step M30's finder: 8 rounds, 1,000 simplex steps, 60 facts |
| `16`, `32`, `48`, `64`, `128` | the finder of this step with the same limits and that many binary digits |
| `sizes` | the same with 10⁶ digits, and notes of each operation: bound, longest number made, and whether each division is exact |
| `corner` | the simplex method alone, as in the first round: a corner, then the bound of each unknown. No fact is derived and no divisor tried |

## The requests

| Set | What | Size |
| --- | --- | ---: |
| `m33` | the six generated files of step M33, each equation as two guards | 10,162 |
| `m45` | the systems of step M45, each for any result | 4,345 |
| `thousands` | 2 to 4 unknowns, 3 to 6 guards, coefficients up to 5,000 and constants up to 20,000 | 1,000 |
| `scaled` | the first 300 systems of step M33's `equalities`, each guard multiplied by a number from 2 to 500 | 300 |
| `long` | for `corner` only: n unknowns and n guards for n = 4, 8, 12, 16, coefficients and constants with up to 8, 32, 128 or 512 digits, 20 of each kind | 320 |

`m33` and `m45` are the controls. `long` never goes to a finder: a limit on digits doesn't limit the divisors that step M30 tries, and that would use up the memory.

## The measures

1. For each operation the bound and the longest number that it makes, products included. The bound may not be smaller. For a pivot the difference may be 2 at most (`need_tight`).
2. Lost answers for each limit. With a limit that reaches the largest bound of a request the reply must be the old one, and with less there must be a halt.
3. Every derivation and point is checked again without Lean.
4. Time of the compiled search: three runs of each way, the second in the reverse order, the median for each request. The price of the check is the difference between `old` and `128` where nothing halts.
5. For `long` the longest number in a table beside the start, the number of steps, and Hadamard's bound for a determinant of order n with such entries.

**The rule:** the smallest limit that loses no answer on any of the four sets is recommended.

## Changes after this was fixed

The requests, limits, measures and the rule haven't changed. After the first run the bound was made cheaper to work out: one length for each equation and not for each number, and the length
of the pivot's equation once and not for each other one. It has the same value. All runs were then made again. The check had cost 54% of the search's time on `m33` before that.

After the review the longest number in a table also counts the table that a round starts with, since a request can end before its first operation. No figure of the report changed.
