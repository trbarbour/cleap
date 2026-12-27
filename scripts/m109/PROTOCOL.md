# Step M109: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-928.md`, M109. Tree: aa683e36 with `Cleap/Bridge/M109Parents.lean`. When this was written `M109Tests` had passed, and `support` had run on no request below.

**The question:** step M53 ends at a row that no natural numbers satisfy. How many of the original rows does this step name, what does it cost to find them, and what is the complete system
worth in comparison?

## The requests

| Set | What | Size |
| --- | --- | ---: |
| `known`, `fresh`, `wide`, `m45`, `thousands` | step M70's five sets, unchanged. None was made for this step | 45, 2,000, 2,000, 4,345, 1,000 |
| `mixed` | made for this step, from the fixed seed 109: 3 to 5 unknowns, 5 to 9 rows, each with 1 to 3 coefficients from -3 to 3 and a constant from -6 to 6. A row that can't hold by itself is drawn again | 2,000 |

**The orders** are fixed: all unknowns but the first, from left to right (`up`), and from right to left (`down`). The limit is 100 rows.
**A case** is a request with an order that ends at such a row, after at least one link or beside a condition on remainders. A row that is there at the start is counted apart: it needs no trace.

## The ways

| Way | What is timed |
| --- | --- |
| `run` | step M53's run on all rows, and a look for the first row that can't hold |
| `traced` | the same, and the numbers of the rows behind it (`support`) |
| `plan` | the same, and the numbers from step M88's program (`plan true`), which makes the recipe of every row of every link |
| `again` | `run` on the named rows only, in the same order |

## The measures

1. **Agreement.** `traced` and `plan` must name the same rows. The numbers must be in range. `parents.py` looks for a solution of the named rows in small numbers without Lean, and there must be
   none. Any failure ends the run.
2. **Size.** Named rows against all rows: sums, median, and how often all are named.
3. **Not needed.** Each named row is left out in turn, and `run` is asked about the others. It is counted how often such a row is still found, and how many rows are left when this is
   repeated from the first to the last. `parents.py` counts the named rows without which there is a solution in small numbers: these are really needed.
4. **Time** of the compiled code, median of five runs with the ways in turn: sums over the cases of each set, the median, the 95th percentile and the largest of `traced` against `run` for
   each case, and how many cases are slower or faster. Requests that are no case are timed too, `traced` against `run`.
5. **Allocation:** the small objects of each way, counted once (`IO.getNumHeartbeats`).
6. **Replay.** How often `again` finds a row that can't hold, and what it costs next to `run`.

**The rules**, for each set with 20 cases or more, both orders together:

- **Naming the rows is worth it** if at most three quarters of the rows are named (sums).
- **The trace is cheap enough to be always there** if `traced` takes at most 10% more than `run` on the cases (sums), and at most 2% more on the requests that are no case.
- **The arithmetic with numbers is worth its own proof beside step M88's** if `traced` isn't slower than `plan` in any set.

## Changed after the first run

`recorded.txt` is the third run, behind the report. Two mistakes in the scripts showed in the first run. The ways, the requests and the rules stayed as they were.

- `again` was the name of two columns, so the first run said that the row is never found again. Its column is now `refound`.
- Requests with a row that can't hold at the start were counted as cases if the run had made a link before it looked. The text above excludes them, and now `parents.py` does too. With them
  the first rule and the third had the same outcome. In the second, `wide` and `thousands` were within the 10% (1.097 and 1.004). Without them no set is.
