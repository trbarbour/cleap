# Report: step CA26G (the rows that are newly settled with more fuel)

26 December 2026 · Claude for Timothy Barbour · Brief: CA26G in `doc/TASK-AGDA-CA26.md` · Trace [`doc/trace/CA26G.md`](../trace/CA26G.md) · Base `aa683e364f5bcb4fb99c9f21cb377e7c0590e88b` · Sources [`agda/clients/CA26G/`](../../agda/clients/CA26G), [`agda/test/refused/CA26G/`](../../agda/test/refused/CA26G), [`agda/ca26g/`](../../agda/ca26g)

## 1. Answer

**Yes: the rows that change from halted to won or lost can be listed without a second table, and without a first one.** `updates` gives for each its number in the request's order and its new end, with the route. Under coverage the list has exactly these rows, each once.

**The list is enough for the new results.** Put into CA24L's old table, it gives every row its new result: won with its value, lost, or still halted (`new-results`).

**A longer route isn't a result.** Rows that are halted again are in a list of their own, `longer`. With both lists the old table becomes the whole new one, routes included (`new-table`).

**Only the paths that ran out of fuel are kept** between two amounts of fuel. Finished parts of the tree aren't in that list, so they are never looked at again. Going on with it equals starting anew with all the fuel (`further-stops`).

**Compiled,** the last four steps of a search over 14 keys take 2.1 ms with 512 finished paths in the tree, against 207 ms with two tables for each step. With 64 keys they take 12 ms, where no table can be made.

The operations, theorems and controls are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

**One pass finds the stopped paths.** `stops` keeps for each the route, the decisions, and the draw that couldn't be paid.

**The new units go below these draws only.** `new-ends` runs CA20C's `ends` there and keeps the kinds that are asked for. `further` gives the paths that stop again.

**A path becomes numbers.** Its rows are spread over the request's order, because the tree can draw the keys in any order. `spots` walks the request once. A key that the path drew adds its power of two or nothing, and an open key gives both halves. No row is made and no table is searched.

**The order of the list** is that of the paths, and for one path that of the request. For opposing draw orders the numbers don't rise throughout: 4, 6, 5, 7 (`last-unit`).

## 3. What is proved

| Statement | Needs coverage | Name |
| --- | --- | --- |
| Going on from the stopped paths equals finding them anew | No | `further-stops` |
| The new ends with their rows are the rows of all paths at `f + g`, filtered by "halted at `f`" and by the kind | Yes | `sparse` |
| Read at the numbers, the table has the path's rows, in order | No | `spots-exact` |
| **Each update is a row that was halted, with its new end, and that end is won or lost** | Yes | `change-means` |
| **Each such row is among the updates** | Yes | `change-there` |
| No row is there twice | Yes | `change-once` |
| **Old table and updates give all new results** | Yes | `new-results` |
| **Old table, updates and longer routes give the new table** | Yes | `new-table` |
| A finished path stays as it is | No | `fate-stays` |

`change-means`, `change-there` and `change-once` hold for any choice of kinds, for example only winners. Fuel is `f` before and `f + g` after, for all `f` and `g`, zero included.

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| Opposing draw orders, the last unit | All eight rows, numbers 0, 1, 2, 3, 4, 6, 5, 7 | `last-unit` |
| No progress | No update, eight longer routes; the next unit settles all | `no-progress` |
| No new unit | No update, the table stays | `no-unit` |
| A single late winner | Two rows lost, then one lost and one won, then nothing | `late-steps`, `only-winner` |
| What is kept for it | One path, one path, none | `late-kept` |
| The old table with the updates | Right results, two rows still halted | `late-patched` |
| A key requested twice and drawn twice | Four rows, 0, 2, 1, 3 | `repeated` |
| A key decided before | Two of four rows | `preset` |
| 64 keys | The last two of 2^64 rows | `long` |
| The request leaves out a drawn key | Each row is listed twice | `uncovered` |

**Two wrong accounts,** each with a passing neighbour:

| Wrong | Refuted by | Right where |
| --- | --- | --- |
| Every row with another end is settled | `not-any-change` | All changed rows get a result |
| The updates are numbered along the paths | `not-path-numbers` | The tree draws in the order of the request |

The refused files `AnyChange` and `PathNumbers` hold these two, each with an accepted twin.

**Tested by hand, not in CI.** Nine faults were put into copies of `Update`, and Agda refused the proofs each time: a stopped path forgotten, a route without the draw above it, a new end without its old route, a kept path without it, `lost` not taken for a result, a power of two not added, a size not used up, the other bit passed on, and the same number for all rows of the table.

## 5. Compiled

[`agda/ca26g/run.py`](../../agda/ca26g/run.py) compares the program with an account in Python that follows each assignment on its own with both amounts of fuel. **27,136 pairs of fuel of 1,696 searches agree:** the updates, the longer routes, the old table with both, and two tables compared. So do the 1,696 searches in five steps. 7,014 pairs have updates, 1,515 of them beside rows that are halted again. In 477 pairs there is new fuel and no update. The two wrong accounts are noticed in 4,489 and 5,713 pairs.

**What one request enters,** by GHC's own counting, for the last four steps of one unit each. The tree has a finished part, and one long path whose end is the only winner:

| Request | Way | Tree looked at for stopped paths | Ends looked for | Keys passed for numbers | Nodes passed by assignments |
| --- | --- | --- | --- | --- | --- |
| 14 keys, 8 finished paths | kept | 41 | 8 | 91 | 0 |
| | found anew | 152 | 8 | 91 | 0 |
| | two tables | 0 | 0 | 0 | 295,234 |
| 14 keys, 512 finished paths | kept | 1,049 | 8 | 91 | 0 |
| | found anew | 4,184 | 8 | 91 | 0 |
| | two tables | 0 | 0 | 0 | 491,842 |
| 64 keys, 512 finished paths | kept | 1,149 | 8 | 341 | 0 |
| | found anew | 4,584 | 8 | 341 | 0 |

**The finished part is passed once,** in the first pass, and not in any later step.

**Times.** Seven rounds after a warm-up, interleaved, a new process each time, one request in each. The time is that of the whole process, and starting and stopping alone take 0.88 ms.

| Request, 4 steps | Way | Median ms (least to most) | Allocated MB |
| --- | --- | --- | --- |
| 8 keys, 8 finished paths | kept | 1.09 (0.69 to 1.20) | 0.27 |
| | two tables | 3.31 (3.11 to 4.55) | 5.13 |
| 14 keys, 8 finished paths | kept | 1.13 (0.88 to 1.28) | 0.41 |
| | two tables | 81.35 (77.96 to 102.62) | 429.25 |
| 14 keys, 512 finished paths | kept | 2.14 (1.86 to 2.49) | 1.94 |
| | found anew | 3.50 (2.68 to 3.65) | 2.21 |
| | two tables | 207.08 (205.77 to 232.88) | 684.72 |
| 64 keys, 512 finished paths | kept | 11.75 (8.99 to 13.25) | 4.15 |
| | found anew | 10.89 (10.66 to 12.88) | 4.46 |

**The large gain is over the tables.** Between keeping the stopped paths and finding them anew, the times can't be told apart in these runs, except for 14 keys with 512 finished paths. The counts show the difference, but passing a finished path is cheap here.

The largest live data are 1.08 MB, in one more run with a small heap. No run was stopped or skipped. The tables aren't made beyond 14 keys. All loads are in [`times.txt`](../../agda/ca26g/times.txt), the counts in [`recorded.txt`](../../agda/ca26g/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca26g/raw.csv).

## 6. Limits

- **The list has one entry per row.** A path that is settled early in a wide request stands for very many rows. For such cases `new-ends` is the short form: one entry per path, with the route.
- **The updates aren't sorted** by the request's numbers.
- **`updates` and `further` both go through the new units.** One function for both would halve that work.
- `patched` looks up each row in the list, one after the other. It is there for the statement, and is slow for large lists.
- Without coverage a row can be listed twice, and nothing is claimed.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca26g/run.py record'`, then `measure 7 agda/ca26g/raw.csv` | As in section 5. By hand, not in CI |
| `agda/caf2/run.sh roots $(cat agda/ca26g/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base aa683e364f5bcb4fb99c9f21cb377e7c0590e88b` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** sections 1 to 3 without the costs, for all cases. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** entries and times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin.

## 8. Recommendation

1. **Use `updates`** to tell a client which rows have a result now. Keep `stops`, and replace it by `further` after each step.
2. **Send `longer` only to clients that show routes.** Never count it as progress of results.
3. **For wide requests give `new-ends`** first, and numbers only for the rows that are shown.
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
