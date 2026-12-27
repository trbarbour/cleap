# Step M105: what is measured, fixed before the first run

Brief: `doc/TASK-LEAN-AFTER-867.md`, M105. Tree: 79ee97d7 with `Cleap/Bridge/M105Carry.lean`. When this was written `M105Tests` had passed, and nothing had run on the streams below.

**The question:** a system changes, and after each change step M89's driver is asked for the same order. How often can "no solution" be carried over, what does that save with the comparison
paid for, and is it worth naming the rows that the evidence uses?

## The streams

| Kind | What |
| --- | --- |
| `grow` | each request of step M35's five sets (`known`, `fresh`, `unit`, `sparse`, `difference`). It starts with two guards, and the others come one after another, as in step M94 |
| `edit` | the same requests, complete at the start. Then one change of each class below, in an order from a fixed seed (105), and at last the dropped row comes back |

| Class in `edit` | The change | Given to the program as |
| --- | --- | --- |
| `stronger` | the constant of one row is 1 or 2 larger | other rows |
| `weaker` | the constant of one row is 1 or 2 smaller | other rows |
| `order` | the rows in a random order | other rows |
| `factor` | one row times 2 or 3 | other rows |
| `drop` | one row goes | this row goes |
| `new` | a row of the next request with as many unknowns | a row more |
| `back` | the dropped row, at the end | a row more |

The classes are equally frequent because I chose them so. The order takes out all unknowns but the first, from left to right. The limit is 200 rows.

## The ways

| Way | After each change |
| --- | --- |
| `fresh` | step M89's driver, looking before the cleaning, on all rows |
| `reuse` | the kept rows and an ordinary reply as in this step. "No solution" is forgotten |
| `all` | the same, and "no solution" is carried over if every row of the system in which it was found is still there, or a row that says as much |
| `core` | this step: only the rows that the evidence uses are compared |
| `after` | as `core`, but all rows are cleaned before they are looked at |
| `last` | step M53 on all rows, and one look at its last rows. Evidence as in `all` |

## The measures

1. **Replies.** Every way but `last` must have the reply of `fresh`, except that `all`, `core` and `after` may know "no solution" where `fresh` has something else. Then it is counted.
   `carried.py` works out the reply of `fresh` again in Python, and looks for a solution in small numbers wherever a way says that there is none.
2. For each class: moments that follow "no solution", how many of them are carried over by `all` and by `core`, how many have no solution by a new run, and how many are ordinary again.
3. The number of used rows and of all rows.
4. Time of the compiled code for each stream, median of five runs with the ways in turn, for each set and for the streams that never have "no solution".

**The rules:**

- `core` is recommended if it takes less time than `reuse` for `edit` in all five sets, and at most 5% more for `grow` in each.
- If `all` isn't slower than `core` for `edit` in any set, the simpler `all` is recommended in its place.
- Looking before the cleaning is recommended if `core` isn't slower than `after` in any set of either kind.

## Changed after the first run

`first.txt` is the first run, and `recorded.txt` the third, behind the report. The replies and all counts are the same in all runs.

- **The comparison of the used rows.** At first each used row was compared with the new rows one by one, first for equality and then up to a factor. So a row at the end of the list cost a
  division and a comparison for each row before it. Now all rows are asked for equality first. In the first run `core` against `reuse` took 0.95, 1.04, 0.95, 0.90, 0.74 of the time for `edit`,
  and `all` 0.99, 1.26, 1.25, 1.29, 0.92. The rules above stayed as they were.
- **The set `known` once more**, 201 runs instead of 5 (`known.txt`). It has 45 streams that take 2 ms together, and `core` was at 0.95 in the first run and 1.02 in the second. All its
  streams but three have ordinary replies only, and there `core` and `reuse` do the same work.
- **The way `after`, after the second run.** For a row more it looked at the row before comparing it, as `core` does. The review of the PR found that. Now the cleaned rows are looked at, as
  the table says, and everything was run again. For `grow`, `core` against `after` went from 1.01, 0.97, 0.98, 1.00, 0.99 to 0.99, 0.93, 0.97, 0.96, 1.00. The rule has the same outcome.
