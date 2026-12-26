# Step M90: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-811.md`, M90. Tree: 01be3ec8 with `Cleap/Bridge/M90Ends.lean`. Nothing had been measured when this was written. The emitted code of step M21 had been read:
`box` calls `stop` and `start` once each, and each row's `low` is worked out in one of the two only.

**The question:** does one pass over the rows for both ends make the search by boxes faster, in steps M40, M49 and M62?

## The ways

| Way | What |
| --- | --- |
| `library` | step M21's box as it is, with a pass for each end |
| `once` | one pass for both ends (`fold`) |
| `early` | one pass that stops where no number is left (`cut`) |

## The programs, at equal credit

| Program | What |
| --- | --- |
| `boxes` | step M40's boxes alone, at most 2,000 numbers |
| `turns` | step M49 with its budget of 30,000 and 200 numbers first |
| `choose` | step M62 with its budget of 30,000 and its policy `reach` at 8 |

## The requests

Those that step M30's finder leaves open, as in step M62, among its sets `base`, `steep`, `sparse` and `equation`, and 4,000 new systems (`held`, seeds 9001 and 9002).

## The measures

1. **Replies**: numbers, numbers tried and simplex steps have to agree. That is proved. `check.py` runs the boxes again with its own code.
2. **Rows read** for the ends, by a twin of the search that counts, and by `check.py`.
3. **Objects allocated**, by Lean's own counter of small objects (`IO.getNumHeartbeats`).
4. **Time**, the median of five runs, every second one with the ways in reverse order. Requests that got slower, and by how much.

**The rule:** a way is recommended if `turns` and `choose` both take at least 5% less time over all sets. The share of the boxes in these programs is given by the program `boxes`.

One container, compiled Lean, nothing else running.

## Changes after this was fixed

None.
