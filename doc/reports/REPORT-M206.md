# Report M206: refuse bad evidence before every row is read

Base: main cad34b50, with [step M203A](REPORT-M203A.md). Task: `doc/TASK-LEAN-AFTER-1570.md`, M206. A study: no public command changes. Theory: `Cleap/Bridge/M206Lazy.lean`. Commands: `M206Confirm.lean`. Tests: `M206Tests.lean`. Trace: `doc/trace/M206.md`. Measurement and rules: `scripts/m206`.

## 1. Result

**The loss of step M203A can be removed at no cost.** `#m206_mixed` looks a row up only when a line asks for it, for the first 16 lines, and uses step M203's trees after them. Time from syntax to message, relative to `#logic_neg_confirm` **now**, that is, with step M203A. **Before** is the command until then.

| | Requests | mixed | the public command again | before |
| --- | ---: | ---: | ---: | ---: |
| first line wrong, long | 13 | **0.759** | 1.004 | 0.941 |
| first line wrong, new | 8 | **0.820** | 0.973 | 1.086 |
| middle line wrong | 21 | 0.979, 0.977 | 0.979, 0.970 | 1.287, 1.295 |
| last line wrong | 21 | 0.999, 1.028 | 0.996, 1.006 | 1.496, 1.449 |
| right, long | 13 | 1.002 | 1.003 | |
| right, new | 8 | 1.006 | 0.998 | |
| right, dense | 62 | 1.020 | 0.988 | |
| right, 1 to 15 lines | 623 | **0.955** | 1.000 | |

**All seven requests that step M203A made slower are back**: at most 21 ms slower than before, where they were up to 331 ms slower.

**Recommendation: use the mixed check in `#logic_neg_confirm`.** Answers, theorem and axioms stay the same. It is Tim's decision, and adoption would be a step of its own. (Tim chose it on 1 January 2027: [step M206A](REPORT-M206A.md). `#m206_mixed` is gone, since the public command has its check. What is called "now" here is `#m203_one`.)

## 2. Cause and design

The check looked through all rows of the request before it came to the first line: to count them, for the depth of its trees, and to make the trees. In the kernel alone, 10 exams took about 0.65 s to refuse a wrong first line, and 0.3 s before step M203A.

**`atL` looks a row up in the list itself**, by halving. The kernel remembers what a half is, so each is walked through once. `atL_eq` proves that it is `xs[i]?` for every list, position and number of halvings. So nothing has to be counted before, and no other check stands behind it for lists that are too long.

**Two forms**, each proved equal to `confirm` and `confirmAny` for every request and all evidence:

- `#m206_lazy` looks up every row so. It refused a wrong first line just as early (0.743 and 0.815). But right evidence took **1.086** of the time for long requests, over the limit of 1.05 that I had fixed.
- `#m206_mixed` came after that result, with its rules fixed before its own run. Trees pay off when many rows are looked up, and the lists when few are. No line is checked twice.

**A trap in the kernel.** A loop made of recursor steps is nested there, although it is a loop: to find the last of 800 rows took a recursion depth of 194, of Lean's 512. One ordinary definition between the steps, `go f k := f k`, makes the kernel come back first, and the depth is 2. The check before step M203A had that by accident.

## 3. Costs

- **Heartbeats**: 1.005 and 1.006 of now, for long and new evidence.
- **Recursion depth**: the same as now for each of the 21 requests, up to 57.
- **Large requests**: all six accepted by both forms under the ordinary limits. 13 exams took 3.9 s with mixed, and 4.0 s now.
- **Short evidence**: from 6.8 ms faster to 4.1 ms slower at the median.

**A wrong line after the 16th** can still be noticed as late as now. Then the faster functions have already saved time on the lines before it: with the middle line wrong both take less than before step M203A. I tried no other number than 16.

## 4. Conditions

| | lazy | mixed |
| --- | --- | --- |
| 1. the same answers everywhere | held | held |
| 2. a wrong first line: no median over 100 ms slower than before | held | held |
| 3. a wrong first or middle line: together no slower than now | held | held |
| 4. right evidence, or a wrong last line: at most 1.05 together, no median over 100 ms slower | **failed** | **failed in part**, for four requests with a wrong last line |
| 5. depth at most 1.25 of now, or under 100 | held | held |

**Condition 4, lazy**: 1.086 for long evidence. Medians over 100 ms slower: 9 exams +156 ms with right evidence; with a wrong last line 9 exams +207, 10 exams +199, 110 days +161, 8 exams +153, 45 days +148 and 7 exams +143. The public command against itself broke the limit three times: +112, +120 and +117.

**Condition 4, mixed**: with right evidence held everywhere. With a wrong last line 100 days +156 ms, 110 days +154, 10 exams +148 and 7 exams +104. The public command against itself: 10 exams +267 and 8 exams +137. I ran the three again that were slower in every round. Over eight rounds they are +63, −6 and −4 ms, so I count this as scatter. 10 exams wasn't repeated, since the control was slower still.

## 5. Tests

- The lookup against `xs[i]?`, with 0 to 4 halvings, lists of 0 to 9 rows and positions to 19.
- The mixed check with trees from line 0, 1, 2, 3 and 4 on, for right lines and a wrong one at each place, also where the trees are too small.
- **A wrong first line takes the kernel the same heartbeats with 10 rows and with 1,000**, in both forms. With trees alone it doesn't.
- The commands before and now and both forms say the same, prove the same by the same axioms and leave nothing behind: right evidence; a row, a line and an unknown that isn't there; a later line that uses an early row and an early line; wrong first, middle and last lines; rows of a wrong width; evidence about one value; and checks that stop at the depth or at the heartbeats.

## 6. First unmet

Right evidence still has all its rows made, and reading them from the query is the largest single part of the check.

## Commands

```
lake build Cleap.Tests.M206Tests
LAKE_ARTIFACT_CACHE=false scripts/m206/run.sh DIR                                # the first run
LAKE_ARTIFACT_CACHE=false M206_WAYS=now,again,mixed,before scripts/m206/run.sh DIR2    # the run with the mixed form
python3 -B scripts/m206/tables.py                                                # the tables, from the recorded runs
```
