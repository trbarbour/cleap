# Report: step CA25F (the k-th success in the order of the request)

26 December 2026 · Claude for Timothy Barbour · Brief: CA25F in `doc/TASK-AGDA-CA25.md` · Trace [`doc/trace/CA25F.md`](../trace/CA25F.md) · Base `a5558f9c4fc1f028983c2952829f9404ea8a0f84` · Sources [`agda/clients/CA25F/`](../../agda/clients/CA25F), [`agda/test/refused/CA25F/`](../../agda/test/refused/CA25F), [`agda/ca25f/`](../../agda/ca25f)

## 1. Answer

**The k-th success in the order of the request can be found by counting, whatever order the tree draws its keys in.** `Select.selected` finds the successful paths once. Then it reads the request key by key and picks each open key's bit by the number of successes that have false there. No row before the k-th is made.

**The answer is the k-th row of CA24L's table without the rows that failed or were halted** (`exact`). It has the same bits, route and result, for every number, also one that is too large. The request must cover the tree. Fuel, earlier decisions and repeated keys can be anything.

**The counts are right for every beginning of a row** (`prefix-count`). `counted` gives the number of successes whose bits begin with a given list.

**Compiled, the last of 49,152 successes of a request with 16 keys takes 1.0 ms,** against 402 ms by filtering the table. For the first success filtering is as fast. **Where the two orders agree, CA23P is faster** (section 5).

The operations, theorems and controls are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

**A successful path stands for all rows that agree with its route.** There are 2^n of them, if n open requested keys aren't on the route. Each path starts with its powers of two.

**An open key divides them.** A path that drew the key belongs wholly to one side. Any other path gives half of its rows to each side, so it drops one power. The two sides together have as many rows as before (`shared`). If `k` is below the count of the false side, the bit is false. Otherwise it is true, and the count is taken from `k`.

**When all keys are read, one path is left,** and it is the row's own.

**The bits chosen so far are not decisions.** The tempting way is to count below a bit as if the key had been decided before. Then the tree's draw of that key is free, and with little fuel there are too many successes (`not-as-decided`). Here the search runs once, with the caller's own decisions, so each path has paid for its draws.

## 3. What is proved

| Statement | Needs coverage | Name |
| --- | --- | --- |
| Selection is indexing into the rows of the paths that were found | No | `pick-list` with `weights` |
| Those rows are the table's successes: the same list, so the same order, each as often as there, each with its own route and result | Yes | `hits-are` |
| **`selected k` is the k-th of them, or `nothing` past the end** | Yes | `exact` |
| `counted p` is the number of successes that begin with `p`; for the empty list, the number of all | Yes | `prefix-count`, `all-counted` |
| If each paid split takes the first open key, CA23P's selection gives the same answers | Yes | `same-as-path` |

A tree path says which bits it drew. The proof shows that of all successful paths a row agrees only with the one it follows itself, if it won, and with none if it didn't (`its-own`).

## 4. Controls

`gaps` draws `x`, then `y` and `z` after false, and `z` and `y` after true. Two of the eight rows fail. The six results are the numbers of their rows.

| Case | Result | Name |
| --- | --- | --- |
| `gaps`, all numbers | 0, 2, 2, 5, 6, 7, then `nothing` | `in-order` |
| The same by CA23P | 6 comes before 5 | `by-path-differs` |
| The last success, and one whose path skips `z` | Row, route and result | `whole` |
| Beginnings of zero to four bits | 6 successes, 3 with `x` false, 1 with 10, 2 with 11 | `prefixes` |
| The request names `z` first | Another order | `z-first` |
| Two units of fuel | Only the path that needs no third draw has won | `stopped` |
| Failures, successes and a halted path | Two successes, and a third with one unit more | `three-ends` |
| A key requested twice, one drawn twice | Bits that agree; no success begins with two that don't | `repeated` |
| `x` decided before | Its bit is there, and it isn't on a route | `preset` |
| No success | `nothing` | `none-won` |
| The request leaves a drawn key out | Each row comes twice, and the table has it once | `uncovered` |
| 64 keys | The successes on both sides of each change, the last one, and one too many | `wide-ends` |

**Two wrong ways,** each with a passing neighbour:

| Wrong | Refuted by | Right where |
| --- | --- | --- |
| Take CA23P's k-th success | `not-by-path`, `PathOrder` | The orders agree, or at the first number of the example |
| Count below a bit as if it had been decided before | `not-as-decided`, `FreeDraw` | The fuel is enough for all draws, or for none |

The two refused files each hold an accepted twin.

**Tested by hand, not in CI.** Eight faults were put into copies of `Select`, and Agda refused the proofs each time: the first side not subtracted, a path not halved, a path of the other side kept, a path's sizes taken before its draws, the count of both sides compared, all paths kept on the second side, the paths after a failure left out, and a chosen bit not remembered in the counts.

## 5. Compiled

[`agda/ca25f/run.py`](../../agda/ca25f/run.py) compares the program with an account in Python that lists the assignments and follows each one. **15,571 numbers of 4,065 queries agree,** by `selected`, from the filtered table, and by CA23P against the order of the paths. So do the counts of all beginnings of each row. In 555 queries the successes stand in another order than their paths. CA23P's answer is wrong for the request's order at 2,448 numbers, and the first key taken as decided miscounts in 371 queries.

**What one request enters,** by GHC's own counting, for the last success. The tree draws four keys and a quarter of its 16 leaves fail:

| Request | Way | Ends of the search | Paths looked at | Rows followed |
| --- | --- | --- | --- | --- |
| 16 keys, orders differ | `selected` | 31 | 340 | 0 |
| | Filtered table | 0 | 0 | 65,536 |
| 256 keys, orders differ | `selected` | 31 | 6,100 | 0 |
| 256 keys, orders agree | `selected` | 31 | 550 | 0 |
| | CA23P | its own pass | 12 | 0 |

At each open key each path that is left is looked at once for either side. `selected` never enters the solver that lists completions, and follows no row through the tree, so there is no hidden table.

**Times.** Seven rounds after a warm-up, interleaved, a new process each time, one request in each. The time is that of the whole process, and starting and stopping alone take 0.74 ms.

| Request | Way | Median ms (least to most) | Allocated MB |
| --- | --- | --- | --- |
| 16 keys, first success | `selected` | 1.12 (0.97 to 1.99) | 0.29 |
| | Filtered table | 0.87 (0.71 to 1.07) | 0.28 |
| 16 keys, last success | `selected` | 1.03 (0.93 to 1.13) | 0.29 |
| | Filtered table | 402.32 (396.03 to 406.14) | 1,128.73 |
| 64 keys, last, orders differ | `selected` | 8.75 (8.39 to 11.47) | 0.86 |
| 256 keys, last, orders differ | `selected` | 337.13 (332.69 to 372.61) | 4.86 |
| 256 keys, last, orders agree | `selected` | 313.55 (303.21 to 414.06) | 3.70 |
| | CA23P | 6.03 (5.28 to 8.86) | 10.02 |
| 64 keys, 768 successful paths, orders differ | `selected` | 496.05 (490.30 to 527.94) | 33.84 |
| 64 keys, 768 successful paths, orders agree | `selected` | 237.78 (229.11 to 327.63) | 18.50 |
| | CA23P | 5.69 (4.52 to 6.22) | 7.29 |

The largest live data are 3.62 MB, in one more run with a small heap. No run was stopped or skipped. All loads are in [`times.txt`](../../agda/ca25f/times.txt), the counts in [`recorded.txt`](../../agda/ca25f/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca25f/raw.csv).

## 6. Limits

- **The whole search runs first,** at the given fuel, and all successful paths are held. With many paths that is most of the work. The first success doesn't come sooner than the last.
- **At wide requests the open keys are counted anew for each path,** by comparing keys pairwise. CA22H's index would help, as it does in CA23P, and isn't used here.
- The way back, from a successful row to its number, isn't offered. `prefix-count` has what it needs: the counts at each true bit.
- Without coverage a row can come several times (`uncovered`), and the operation doesn't check coverage.
- A number belongs to one fuel. With more fuel earlier rows can win, and the numbers after them shift.
- Two selections share no work.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca25f/run.py record'`, then `measure 7 agda/ca25f/raw.csv` | As in section 5. By hand, not in CI |
| `agda/caf2/run.sh roots $(cat agda/ca25f/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base a5558f9c4fc1f028983c2952829f9404ea8a0f84` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** sections 1 to 3 without the costs, for all cases. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** entries and times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin.

## 8. Recommendation

1. **Ask CA21F's `literal?` first.** If the orders agree, use CA23P.
2. **Otherwise use `selected`** for a number far into the successes, and the filtered table for the first few.
3. **Never count below a chosen bit by adding it to the decisions.** That changes what the search can afford.
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
