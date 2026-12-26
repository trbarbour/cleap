# Report: step CA22G (the k-th successful completion)

26 December 2026 · Claude for Timothy Barbour · Brief: CA22G in `doc/TASK-AGDA-CA22.md` · Trace [`doc/trace/CA22G.md`](../trace/CA22G.md) · Base `cf83846a` · Sources [`agda/clients/CA22G/`](../../agda/clients/CA22G), [`agda/test/refused/CA22G/`](../../agda/test/refused/CA22G), [`agda/ca22g/`](../../agda/ca22g)

## 1. Answer

**Yes. The k-th successful completion can be selected without listing any rows.** `Success.selected` returns the row, the route of its path, the number of its answer in the runtime's list, and the result. `ranked` gives a successful row its number back.

**Selection is indexing into the list of successes, at every number and for any request** (`select-list`). No coverage is needed for that. A number past the end is refused, and only such a number (`served`, `refused-past`).

**Under coverage this list is CA20C's path order without the failed and halted rows** (`subsequence`). There a row has a rank exactly if it is consistent and succeeds (`has-rank`, `rank-succeeds`), and the two operations are inverse (`rank-select`, `select-rank`).

**Compiled, the last of 3,072 successes takes two comparisons of paths and ten of digits.** The list takes 3,072 steps. But finding the open keys of a wide request is slow: with 256 keys one selection takes about 65 ms at the first position (section 5).

The operations, theorems and controls are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

`ends` lists how each path of the bounded search ends. A lost or halted end is skipped. A successful end stands for 2 to the number of requested keys that its path left open, by CA18D's `need`. If k is below that weight, the row is in this block. If not, the weight is subtracted and the next answer is tried.

Within a block the row is written down at once. The digits of k in base two are the bits of the open keys (`bits`), and CA18D's `by-key` puts each bit at every position of its key. The rank reads the same bits off the row (`read`, `row-back`).

**No assumption is made about the two sides of a split.** They can have very different numbers of successes, and one side can have none.

## 3. What is proved

| Statement | Needs coverage | Name |
| --- | --- | --- |
| For every k: the selection is the list's member at k, or nothing | No | `select-list` |
| The answer with the number that is returned is the result, in `Kics.Runtime.search`'s own list. The route is that of a successful end, and the row completes it | No | `occurrence` |
| A rank is a number at which the row is selected | No | `rank-select` |
| Every selected row has a rank | No | `selected-has-rank` |
| The rows are the successful subsequence of `by-path` | Yes | `subsequence`, `select-row` |
| Every number below the count is served, every other one refused | Yes | `served`, `refused-past` |
| A row has a rank exactly if it is consistent and succeeds | Yes | `has-rank`, `rank-succeeds` |
| Selected at k, then the rank is k | Yes | `select-rank` |

**The last one is false without coverage.** If the request leaves a drawn key out, a row can succeed on two paths. It is served at both numbers and has the first as its rank (`uncovered`).

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| Unequal branches: all rows with x false fail, and three of the other four succeed | Numbers 0 to 2, then a refusal | `mixed-three`, `mixed-ranks` |
| Stops | At fuel 2 the third success is halted and has no number | `stopped`, `RankOfHalted` |
| No success at all | Refused at 0 | `none-wins` |
| Four equal answers | Numbers 0 to 3 of the answers, two rows each, all with result 7 | `four-sevens` |
| A key requested twice, a preset, an unused key | One bit for each key | `repeated`, `preset`, `unused` |

| Wrong account | Refuted by |
| --- | --- |
| Each side of a split has half of the successes | `not-halves`, `EqualHalves`. It is right where the sides are equal (`halves-neighbour`) |
| The number in the list of all rows is the same | `not-failures` |

`EqualHalves` and `RankOfHalted` are refused files, each with an accepted twin.

**Tested by hand, not in CI.** Seven faults were put into copies of `Success`, and Agda refused the proofs each time: a block not subtracted, a lost end counted as an answer, the same number for all answers, the route forgotten, a block not added in the rank, a wrong digit, and a block one too large.

## 5. Compiled

[`agda/ca22g/run.py`](../../agda/ca22g/run.py) compares the program with an account in Python that lists the assignments, follows each one, and sorts them by the bits their paths paid for.

**40,992 requests agree,** from 8,480 random queries, at each number and two past the end: by selection, with the rank back, and in the list. In 3,284 queries nothing succeeds, in 684 halted rows stand beside successes, and in 1,595 two answers have one result. The selector by equal halves is wrong at 10,153 numbers.

**What one request enters,** by GHC's own counting. The tree draws some keys one after the other, and each succeeds at once if it is false. So the first answer has half of all rows, the next one a quarter, and so on.

| Keys, drawn, number | Paths | Digits | Solver | List: steps | List: solver |
| --- | --- | --- | --- | --- | --- |
| 12, 2, first | 1 | 11 | 0 | 1 | 29 |
| 12, 2, last | 2 | 10 | 0 | 3,072 | 3,110 |
| 12, 6, last | 6 | 6 | 0 | 4,032 | 4,170 |
| 64, 16, last | 16 | 48 | 0 | not run | |

**Times.** Seven rounds after a warm-up, interleaved, a new process each time, on an otherwise idle container with four processors. The time is that of the whole process, and starting and stopping alone take 0.94 ms.

| Keys, drawn, number | Way | Requests in the process | Median ms (least to most) | Allocated MB |
| --- | --- | --- | --- | --- |
| 14, 2, first | Selection | 100 | 3.92 (3.53 to 5.64) | 3.88 |
| 14, 2, first | List | 100 | 3.18 (2.98 to 3.94) | 5.50 |
| 14, 2, last | Selection | 100 | 4.90 (4.46 to 5.87) | 4.56 |
| 14, 2, last | List | 1 | 2.51 (2.27 to 2.54) | 6.47 |
| 64, 2, last | Selection | 100 | 155 (152 to 227) | 27.9 |
| 256, 2, first | Selection | 100 | 6,580 (6,206 to 6,997) | 263 |
| 256, 2, last | Selection | 100 | 8,579 (8,282 to 9,322) | 275 |
| 256, 16, last | Selection | 100 | 34,302 (33,489 to 35,908) | 396 |

- **A late number is where selection helps.** With 14 keys it takes about 0.04 ms, against 1.6 ms for the list. At the first number the lazy list is as good.
- **Four times the keys take about 55 times as long.** The likely reason is `need`: it compares each open requested key with all those before it, and the keys of this test are up to 256 digits long. A late answer pays that again for each successful end before it.
- The most live data in any run was 1.04 MB.

All loads are in [`times.txt`](../../agda/ca22g/times.txt), and the raw samples in [`raw.csv`](../../agda/ca22g/raw.csv).

## 6. Limits

- **The ends are walked in order,** so a late number passes all ends before it, lost and halted ones included.
- The open keys are worked out anew for each successful end. An index that is kept up to date along a path would avoid it.
- A number belongs to one fuel. With more fuel new successes can appear between the old ones.
- Coverage is not checked by the operations. Without it the rank may be another number of the same row.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca22g/run.py record'`, then `measure 7 agda/ca22g/raw.csv` | As in section 5. By hand, not in CI |
| `agda/caf2/run.sh roots $(cat agda/ca22g/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base cf83846ae29528ce7e2e739ab03a8aba67974fe8` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs the eight parts on the PR |

**Proved:** sections 1 to 3, for all cases. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** entries and times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin.

## 8. Recommendation

1. **Use `selected` for a late page of results,** and the lazy list to read from the start.
2. **Speed up the open keys before offering this for wide requests.**
3. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
