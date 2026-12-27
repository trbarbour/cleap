# Report: step CA22I (how many assignments can still win)

26 December 2026 · Claude for Timothy Barbour · Brief: CA22I in `doc/TASK-AGDA-CA22.md` · Trace [`doc/trace/CA22I.md`](../trace/CA22I.md) · Base `cf83846a` · Sources [`agda/clients/CA22I/`](../../agda/clients/CA22I), [`agda/test/refused/CA22I/`](../../agda/test/refused/CA22I), [`agda/ca22i/`](../../agda/ca22i)

## 1. Answer

**When fuel stops a search, the final number of successful rows lies between the rows already won and those plus the waiting rows** (`in-interval`). The final number is defined without fuel and without a search. The request must cover the tree.

**The upper number can be lowered by asking the solver whether a stopped block still has a row that passes its guards** (`in-checked`). If it has none, the block's rows are taken off. An impossible block is settled before its first draw.

**Both intervals are nested: more fuel never widens them** (`nested`, `checked-nested`). When the search is exhausted, the basic interval is one number (`settled`).

**The status stays the search's own** (`same-status`). It can be `cut` while the interval is already 0 to 0.

**The check can cost more than finishing the search.** Early, one check took the place of 4,096 paths. One draw before the end, 2,048 checks took about four times as long as finishing (section 5).

The operations, theorems and controls are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

Each end of the bounded search stands for 2 to the number of requested keys that its path left open, by CA18D's `need`. `interval` adds up the successful ends for the lower number, and the successful and halted ones for the upper number.

`checked` puts a mark beside each end. At an end in a block, the mark is CA19B's `solved` for that block's keys and guards, under the decisions of the end's own path, and only its first row is asked for. A split that fuel stops isn't looked into, so its rows stay possible. The marks are lazy: only a halted end asks.

**Both numbers come from the same ends,** so the check can lower the upper number and nothing else.

## 3. What is proved

`final` counts the rows of CA20C's table of assignments that succeed in `runs`, which follows one assignment to its result.

| Statement | Needs coverage | Name |
| --- | --- | --- |
| Any marks that are false only where all rows fail give two bounds | Yes | `between` |
| The basic interval holds the final number, for any tree | Yes | `in-interval` |
| An assignment whose own path ends at a mark `false` has no result | No | `no-result` |
| The checked interval holds the final number, for any plan | Yes | `in-checked` |
| One unit of fuel more: the lower number doesn't fall and the upper one doesn't rise | Yes | `nested`, `checked-nested` |
| The checked interval has the same lower number, and its upper number isn't larger | No | `tighter` |
| The ends beside the marks, and the status, are the search's | No | `same-ends`, `same-status` |
| Exhausted: the two basic numbers are equal | No | `settled` |

**Why the checked interval is nested.** A solution under more decisions is also one under fewer. So a mark can turn false along a path, but never true again. And a path that succeeds shows that all marks above it were true.

**Without coverage the intervals mean nothing** (`uncovered`). If a drawn key isn't requested, a row is counted on both sides, and the lower number rises above the final one.

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| An impossible block, nothing paid | 0 to 8, checked 0 to 0, status `cut` | `impossible-now`, `still-cut` |
| A guard that always holds | 0 to 8 both times, final 8: the check teaches nothing | `tautology-now` |
| Failed, won and waiting rows, fuel 0 to 3 | 0 to 8, 0 to 4, 2 to 4, 3 to 3 | `mixed-bounds` |
| One key at two positions that must differ | Checked 0 to 0. With two keys it stays 0 to 8 | `repeated` |
| A preset against a guard | Checked 0 to 0 | `preset` |
| Impossible blocks behind a stopped split | 0 to 8, and 0 to 0 with one unit more | `hidden-bounds` |

| Wrong account | Refuted by |
| --- | --- |
| A stopped row counts as lost | `not-stopped-lost`, `StoppedLost` |
| Equal numbers mean that the search is complete | `not-settles-status`, `StatusFromBounds` |
| A block is given up as soon as one of its rows fails | `not-strict` |

`StoppedLost` and `StatusFromBounds` are refused files, each with an accepted twin.

**Tested by hand, not in CI.** Six changes were put into copies of `Bounds`, and Agda refused the proofs each time: a halted end counted as lost, or as won, a stopped split given up, the check reversed, a wrong weight, and the check made without the bits of the path. The last one would only give a weaker bound.

## 5. Compiled

[`agda/ca22i/run.py`](../../agda/ca22i/run.py) compares the program with an account in Python that follows each assignment and tries every row of a stopped block. **21,616 requests agree,** in both intervals and in the status, and the final number lies in each interval. In 6,912 of them fuel stops something. Among these:

- the check lowers the upper number in 2,108
- the upper number is already the final one in 2,822 with the check, and in 1,398 without it
- in 659 no row can win any more

The wrong account that gives up blocks too early falls below the final number at 434 requests.

**What one request enters,** by GHC's own counting, for one block of 12 keys. The search is Kics.Runtime, CA14C.Program and CA20C.Ends, and the solver is CA13H, CA15A and CA19B.Told.

| Guards, paid draws | Basic | Entries | Checked | Entries: search and solver |
| --- | --- | --- | --- | --- |
| No row can win, 0 | 0 to 4,096 | 309 | 0 to 0 | 334 and 360 |
| No row can win, 11 | 0 to 4,096 | 1,218,560 | 0 to 0 | 1,968,128 and 2,918,401 |
| No row can win, all 12 | 0 to 0 | 542,718 | the same | none by the solver |
| Every row wins, 11 | 0 to 4,096 | 1,218,560 | 0 to 4,096 | 2,848,768 and 2,834,433 |
| Two rows win, 6 | 0 to 4,096 | 27,840 | 0 to 128 | 41,444 and 69,489 |
| Two rows win, 11 | 0 to 4,096 | 1,218,560 | 0 to 4 | 1,968,988 and 3,200,681 |
| Two rows win, all 12 | 2 to 2 | 513,636 | the same | none by the solver |

_Added on 27 December 2026, with CA28A: `CA19B.Told` now takes its conditions from `CA19A.Compile`, which `run.py` counts as a module of the solver too. All keys of these blocks are different, so the number of conditions hasn't changed. Only their computation has: the renaming of conditions, twice for each position, is gone. The solver's entries fall by 1 to 13%, and those of the search by 4 to 8%, for example to 1,806,336 and 2,553,857 in the second row. `recorded.txt` has the new numbers. The intervals are the same. The table above and the times below are from before._

**Times.** Seven rounds after a warm-up, interleaved, a new process each time, with 5 equal requests in it, on an otherwise idle container with four processors. The time is that of the whole process, and starting and stopping alone take 1.09 ms.

| 5 requests | Basic: median ms (least to most) | Checked: median ms (least to most) | Finishing the search: median ms |
| --- | --- | --- | --- |
| No row can win, 0 paid | 0.97 (0.91 to 1.21) | 1.05 (0.87 to 1.51) | 45.0 |
| No row can win, 6 paid | 2.78 (2.32 to 2.99) | 6.04 (5.75 to 6.95) | 45.0 |
| No row can win, 11 paid | 67.9 (56.5 to 105) | 178 (168 to 261) | 45.0 |
| Every row wins, 11 paid | 58.2 (57.2 to 62.9) | 197 (194 to 256) | 198 |
| Two rows win, 11 paid | 58.2 (55.4 to 79.3) | 187 (173 to 242) | 50.0 |

- **Check early, not late.** With nothing paid the check decides in one step what the search needs 4,096 paths for. With 11 of 12 draws paid, finishing takes 50 ms and gives the exact number, while the check takes 187 ms and gives 0 to 4.
- **Even the basic interval costs more than finishing there.** Each halted end needs a count of its open keys, and a lost end doesn't.
- At 11 paid draws the check allocates 577 to 637 MB, against 41 MB for the basic interval. The most live data in any run was 4.52 MB.

All loads are in [`times.txt`](../../agda/ca22i/times.txt), and the raw samples in [`raw.csv`](../../agda/ca22i/raw.csv).

## 6. Limits

- The check only lowers the upper number. A block whose waiting rows all win keeps its lower number until it is paid.
- It says whether a row passes, not how many. Two waiting rows of which one can win both stay possible, if they belong to one end.
- Splits that are stopped aren't looked into. The blocks below could be checked one by one, at the price of a check for each.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca22i/run.py record'`, then `measure 7 agda/ca22i/raw.csv` | As in section 5. By hand, not in CI |
| `agda/caf2/run.sh roots $(cat agda/ca22i/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base cf83846ae29528ce7e2e739ab03a8aba67974fe8` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs the eight parts on the PR |

**Proved:** sections 1 to 3 without the costs, for all cases. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** entries and times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin.

## 8. Recommendation

1. **Show the basic interval beside a stopped search.** It needs no solver.
2. **Check a block once, when the search reaches it and before its first draw.** Don't check at every halted end inside it.
3. **Keep the interval apart from the status.** A caller who stops at 0 to 0 should say that the bounds decided it.
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
