# Report: step CA23F (bounds on wins from one question per block)

26 December 2026 · Claude for Timothy Barbour · Brief: CA23F in `doc/TASK-AGDA-CA23.md` · Trace [`doc/trace/CA23F.md`](../trace/CA23F.md) · Base `ebae4568` · Sources [`agda/clients/CA23F/`](../../agda/clients/CA23F), [`agda/test/refused/CA23F/`](../../agda/test/refused/CA23F), [`agda/ca23f/`](../../agda/ca23f)

## 1. Answer

**Two bounds on the final number of winning assignments can be read off CA20D's account, with one question to the solver for each stopped block.** The question is whether any row passes the block's guards. It is asked once, however many units of the block are paid, and none of the paid prefixes is followed.

**The final number always lies between the two** (`in-interval`), if the request covers the plan. It is defined without fuel and without a search.

**More fuel never widens the interval** (`nested`). No revised policy was needed. An exhausted search closes it at the final number (`settled`).

**The status stays separate** (`same-state`). The interval can be 0 to 0 while the search is cut.

**Compared with finishing:** one question starts the solver as often as finishing the block on the account does. It saves the listing of the solutions and nothing else. So it is cheaper only where many rows win: 12 rows built against 4,095 for a block of 12 free keys. Finishing by CA21E's count of paths makes 4,095 draws instead (section 6).

The operations, theorems and controls are in the verified core. No earlier module changes.

## 2. How it works

Each item of the account gives two numbers, and they are added up. "All rows" means all assignments to the requested keys that agree with the item's decisions, 2 to the number of open ones.

| Item | Lower number | Upper number | Question |
| --- | --- | --- | --- |
| A finished block | Its solutions, each times what one solution stands for | The same | None |
| A stopped block that has a solution | What one solution stands for | All rows | One |
| A stopped block that has none | 0 | 0 | One |
| A split that is stopped | 0 | All rows | None. Its blocks haven't been reached |

One solution stands for 2 to the number of requested keys that are still open after the block (`per-row`).

CA20D's account doesn't keep the decisions of a finished block, so its solutions can't be weighted from the account alone. `tagged` puts the weight beside each item. Without the weights it is CA20D's account, item for item (`actual`).

## 3. What is proved

`final` filters CA20C's table of assignments by whether CA20C's `result-under` gives a result.

| Statement | Needs coverage | Name |
| --- | --- | --- |
| The items are CA20D's account, and the status is that of the runtime's search | No | `actual`, `same-state` |
| **The final number lies in the interval at every fuel** | Yes | `in-interval` |
| **The interval at f + g lies inside the one at f** | Yes | `nested` |
| Exhausted: both numbers are the final one | Yes | `settled` |
| The final number is the sum over the plan's blocks of their weighted solutions | Yes | `by-blocks-final` |
| The solutions of a block, weighted, are at most all rows | Yes | `block-fits` |
| CA21E's count of a paid block is its solutions, weighted | No | `block-count` |
| At most one question for each item that waits | No | `few-questions` |

**Why it is nested.** A stopped block keeps its decisions while it is being paid, so the question and its answer stay the same. When it is finished, its number lies between the two bounds, by `block-fits`. A stopped split starts with all its rows, and its two sides share exactly those.

## 4. A block that can win has prefixes that can't

The question is about the whole block. **"Yes" doesn't say that each paid prefix can still win.**

The smallest case is a block that draws x and y and wants both true. With one unit it has two prefixes. The one with x false has no solution, and the one with x true has one (`feasible-block`, `prefixes`).

So a lower number of one winner for each prefix is wrong: it promises 2 here, and 1 wins (`prefix-counts`, `OnePerPrefix` refused). Counting one for the block is right at every fuel (`prefix-bounds`).

**This is also what the policy gives up.** Asking each prefix separately, as CA22I does, can lower the upper number as the block is paid. Here it stays at all rows until the block is finished. In return the number of questions doesn't grow, and the lower number is better than 0 from the start.

## 5. Controls

| Case | Intervals for fuel 0, 1, 2 | Final | Name |
| --- | --- | --- | --- |
| **Every row wins** (two draws, three requested keys) | 2 to 8, 2 to 8, 8 to 8 | 8 | `always-bounds` |
| **No row wins** | 0 to 0 each time | 0 | `never-bounds` |
| **Two solutions** | 2 to 8, 2 to 8, 4 to 4 | 4 | `two-winners` |
| Failed, won and stopped blocks | 0 to 8, 0 to 4, 3 to 4, then 3 to 3 | 3 | `mixed-bounds` |
| Impossible blocks behind a stopped split | 0 to 8, then 0 to 0 | | `hidden-bounds` |
| One key at two positions that must differ | 0 to 0 | | `repeated` |
| x decided against the guard, and for it | 0 to 0, and 2 to 4 then 2 to 2 | 2 | `preset` |
| Eight draws, six paid: 64 prefixes | One item, one question | | `wide-questions` |

| Wrong account | Refuted by |
| --- | --- |
| **One winner for each stopped prefix** | 2 against 1 (`OnePerPrefix` refused) |
| A closed interval means that the search is done | `not-closed-is-done`, `ClosedIsDone` refused |
| A block with a solution wins with all rows | 8 against 4 (`SomeIsAll` refused) |
| The answers are the winners | 2 answers, 4 assignments (`AnswersAsWinners` refused) |

Four refused files, each with an accepted twin.

**Tested by hand, not in CI.** Seven changes were put into copies of `Interval`, and Agda refused the proofs each time: a stopped split counted as lost; the lower number of a stopped block raised to all rows; "no solution" read as "some"; solutions not weighted, or weighted by the keys before the block; the question asked without the earlier decisions; and a split that costs nothing.

## 6. Compiled

[`agda/ca23f/run.py`](../../agda/ca23f/run.py) compares the program with an account in Python that makes every assignment below each item and tries it. **22,164 requests agree,** in both numbers, the status and the number of questions. The final number lies between the bounds each time, and no interval is wider than the one with a unit less. For 3,694 of them CA21E's count by paths was run too, with fuel for everything, and gives the final number.

In 4,319 requests fuel stops something. In 660 of these the interval is one number already. The upper number is the final one in 1,815, and the lower one in 1,570. The wrong account with one winner for each prefix promises too much at 1,040 requests.

**What one request enters,** by GHC's own counting, for one block of 12 keys:

| Block | Paid | Answer | Solver starts | Rows it builds, whole or in part | Draws of the search |
| --- | --- | --- | --- | --- | --- |
| Every row wins | 0, 6 or 11 | 1 to 4,096 | 1 | 12 | 0 |
| | all 12 | 4,096 | 1 | 4,095 | 0 |
| | by paths | 4,096 | 0 | 0 | 4,095 |
| No row wins | 0, 6 or 11 | 0 to 0 | 1 | 0 | 0 |
| | all 12 | 0 | 1 | 0 | 0 |
| | by paths | 0 | 0 | 0 | 4,095 |
| Two rows win | 0, 6 or 11 | 1 to 4,096 | 1 | 12 | 0 |
| | all 12 | 2 | 1 | 23 | 0 |
| | by paths | 2 | 0 | 0 | 4,095 |

`All 12` finishes on the account, whose blocks go to the solver. `By paths` is CA21E's count on the runtime's ends.

With 64 blocks under six splits, 64 questions build 384 rows, and finishing builds 4,032 (`recorded.txt`).

**Times.** Milliseconds for five equal requests in one new process, median (least to most) of seven rounds. A process without a request takes 3.64 (3.37 to 3.77).

| Block | Bounds, 6 paid | Finished on the account | Finished by paths |
| --- | ---: | ---: | ---: |
| Every row wins | 3.75 (3.71 to 4.25) | 6.55 (6.13 to 6.84) | 111.03 (106.09 to 125.99) |
| No row wins | 4.07 (3.82 to 4.51) | 4.14 (4.03 to 4.72) | 44.81 (42.53 to 47.85) |
| Two rows win | 3.94 (3.83 to 4.09) | 3.99 (3.80 to 4.59) | 43.74 (43.25 to 45.78) |

The bounds and the finished account differ clearly only where every row wins. Elsewhere the difference is within the spread. Finishing by paths is far slower in all three. The bounds take most of their time for starting the process, so I give no ratio.

The bounds allocate 0.37 to 0.76 MB for five requests, the finished account 0.76 to 9.4 MB, and the paths 65 to 88 MB (`times.txt`, all rounds in `raw.csv`). The machine had four processors. My two other jobs on it were paused for the timing, and the load of 1.56 in `times.txt` is what was left of their average.

## 7. Limits

- **Coverage has to be supplied.** Without it the closed interval can lie above the final number (`uncovered`).
- **One question starts the solver, and the solver eliminates the whole conjunction before it gives a first row.** Only the listing of the other rows is saved.
- The upper number of a block stays at all rows until its last unit. A block without guards is an example: every row wins, and the interval doesn't say so.
- Stopped splits aren't looked into.
- The interval is about CA19B's plans, not about arbitrary trees.

**Recommendation:** for a caller who wants to say something about the number of winners before the search is done, take the interval, always with the status beside it. Don't take it to save time where a block has few solutions: finishing that block on the account costs the same. Nothing is proposed for the shared code.

## 8. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=ebae456899639f7dd39a180768dd92b1036548c9 agda/scripts/check.sh` | Passed, all eight parts, in 65 minutes beside other whole checks. The four refused files fail with the error and text they name |
| `agda/caf2/run.sh roots $(cat agda/ca23f/roots.txt)` | Passed. The five modules reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca23f/run.py check'`, and `time` | As in section 6. By hand, not in CI |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 5 inside Agda, and the finite comparison of section 6. **Observed in compiled code:** the entries. **Measured:** the times. **Trusted for section 6 only:** the reader of requests, Agda's compiler, GHC and the Python account.
