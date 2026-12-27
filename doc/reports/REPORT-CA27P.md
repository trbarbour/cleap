# Report: step CA27P (numbers across several blocks)

27 December 2026 · Claude for Timothy Barbour · Brief: CA27P in `doc/TASK-AGDA-CA27.md` · Trace [`doc/trace/CA27P.md`](../trace/CA27P.md) · Base `00ab5f02a4c3d27af90162ce1275743d0e35bfe4` · Sources [`agda/clients/CA27P/`](../../agda/clients/CA27P), [`agda/test/refused/CA27P/`](../../agda/test/refused/CA27P), [`agda/ca27p/`](../../agda/ca27p)

## 1. Answer

**Yes: the successful rows of several blocks can be numbered together, in the order of the request.** The number gives the row and its block, and the row gives the number. Each block is solved once. No row before the wanted one is made.

**It agrees with the search.** For every plan, request and fuel, the row with the number `k` is the k-th success in CA25F's list, with the same result (`as-in-search`).

**A plan's blocks never share a row** (`plan-apart`). For blocks from elsewhere, `checked` solves each pair once. It returns a row that two blocks have, or a proof that there is none.

**It is much faster than CA25F where blocks are wide.** With 16 keys and four blocks of 14 draws, one row in the middle takes 1.0 ms against 403. CA25F walks each successful path, and here a block is one solution, however many paths it has.

The definitions and theorems are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

**All blocks are solved over the positions of the request,** as in CA26F, with the first requested key oldest. The bits of the splits that lead to a block are conditions like any other.

**One key is read for all blocks at once.** If the key is open in a block, half of that block's rows have `false` there. If older keys define it, all of them do, or none. The sum over the blocks that are left is the number of rows with `false`. The wanted number is below that sum, or the sum is taken off and the bit is `true`. Then the blocks without that bit are dropped.

**From a row to its number** the same sums are added wherever the row has `true`.

**Fuel comes first.** `funded` walks the plan with the fuel and the earlier decisions of the search, and leaves out the blocks that the search would cut. Only after that are bits chosen. A chosen bit is never a decision, so it pays for nothing.

## 3. What is proved

For any solved blocks, shared rows included:

| Statement | Name |
| --- | --- |
| Picking is indexing into the table of all rows, each with the blocks that have it | `pick-is` |
| From a row's number on, as many numbers as it has blocks give this row | `number-row` |
| What a pick gives has the right blocks and the right number | `pick-right` |

For any blocks said by conditions on the request:

| Statement | Name |
| --- | --- |
| **The number `k` gives the k-th entry of the list of successes,** or nothing on both sides | `chosen-is` |
| The number of successes, before any row is made | `how-many-is` |
| A row that a block has gets a number, and that number gives the row. Any other row gets none | `number-chosen`, `no-number` |
| If no row has two blocks: a number gives a row with that number, and the rows are the successful rows of the request, each once and in order | `chosen-number`, `rows-are` |
| Two blocks share a row, or no two do | `checked` |

For the blocks of a plan, with any fuel, earlier decisions and request:

| Statement | Name |
| --- | --- |
| No row has two blocks | `plan-apart` |
| The rows and results are those of the search's own successes, in the same order | `same-successes`, `as-in-search` |
| So they are CA25F's `selected`, if the request covers the plan | `as-CA25F` |

**Coverage is needed only for the last line,** because CA25F's program needs it. A key that the plan asks for and the request doesn't name counts as `false` in the list of successes. So one side of such a split has no rows.

**Disjointness is said of the requested rows,** not of the blocks' own draws. Two blocks can differ in a draw and still show the same row.

## 4. Controls

| Case | Result | Name |
| --- | --- | --- |
| The plan splits on y, the request has x first | The blocks take turns at every row | `turns-rows`, `turns-back` |
| Three blocks with 2, 1 and 2 rows, and guards | Five rows in order. A row that loses has no number | `uneven-rows`, `uneven-back` |
| Two blocks that differ only in y, y isn't requested, the split's bit is forgotten | The check finds a shared row. Without the check the row has two numbers | `forgetful-found`, `forgetful-rows` |
| The same with y requested | Apart | `apart-with-y` |
| Different conditions with one row in common | Found | `hidden-overlap` |
| A block that two units of fuel don't pay for, unless x is decided early | No rows from it | `lopsided-rows` |
| No block, a block that fails, nothing requested, a repeated key, an earlier decision | As written by hand | `edges`, `twice`, `before-it` |
| 65 keys, two blocks that take turns, 2⁶⁵ rows | The right blocks in the middle, and nothing past the end | `wide-rows` |

**Three wrong accounts,** each with a passing neighbour and a file that Agda must refuse:

| Wrong | Refuted by | Right where |
| --- | --- | --- |
| The blocks are numbered one after the other | `not-in-turn`, `InTurn` | The plan splits on the first requested key |
| Successes with x true are counted with x decided before the search | `not-early`, `DecidedEarly` | The fuel is enough without that |
| The bit of a split is forgotten | `forgetful-found`, `Forgotten` | There is one block only |

**Tested by hand, not in CI.** Eight faults were put into copies of `Merge` and `Blocks`, and Agda refused the proofs each time: an open key that doesn't halve, a sum that isn't taken off, a sum that isn't added, a defined key taken as open, a split without fuel that is entered, a split's bit forgotten, a block that isn't paid for, and earlier decisions forgotten.

## 5. Compiled

[`agda/ca27p/run.py`](../../agda/ca27p/run.py) compares the program with an account in Python that follows each assignment through the plan, and knows no store and no numbers. **5,760 queries with 13,248 rows agree:** all rows by number, all numbers from the rows, the totals, and the check for shared rows.

- In 981 queries several blocks have rows, and in 463 they take turns.
- CA25F gives the same rows in all 3,236 queries whose request covers the plan.
- Without the bits of the splits, 4,260 queries have a row in two blocks. The check finds one each time, and none in the others.
- Numbering the blocks one after the other is wrong in 491 queries, and deciding the first key early in 1,051.

**Times.** Seven rounds after a warm-up, interleaved, a new process each time. The time is that of the whole process, and starting and stopping alone take 0.80 ms. CA25F's paths are found once for all rows of a request. All rows are in the middle of the list, and the blocks take turns.

| Request | Rows | Blocks | CA25F |
| --- | --- | --- | --- |
| 16 keys, 2 blocks of 4 draws | 1 | 1.02 | 0.95 |
| | 32 | 1.46 | 1.96 |
| 16 keys, 8 blocks of 4 draws | 32 | 2.01 | 5.32 |
| 64 keys, 8 blocks of 4 draws | 1 | 2.09 | 29.19 |
| | 32 | 5.64 | 58.06 |
| 64 keys, 32 blocks of 4 draws | 1 | 5.89 | 93.85 |
| | 32 | 11.54 | 175.69 |
| 12 keys, 4 blocks of 10 draws | 1 | 0.94 | 18.93 |
| 16 keys, 4 blocks of 14 draws | 1 | 1.00 | 403.04 |
| 64 keys, 4 blocks of 62 draws | 1 | 4.06 | not run |

These are medians in ms. For two blocks of 4 draws and 16 keys, a single row can't be told from the start of the program in either way. The last request was not run with CA25F, because its paths double with each draw.

**Where the time goes.** For 64 keys and 32 blocks, solving and counting alone take 5.58 of the 5.89 ms. Each further row looks at the blocks that are left, about 4,000 looks for 32 blocks. CA25F makes about 4,800 looks for the same row, so the number of looks doesn't explain its time. Each of its looks searches a path for the key, and its paths must be weighed first.

**Checking all pairs** of 32 blocks solves 496 stores and takes 14.7 ms. It isn't needed for a plan.

The largest live data are 0.41 MB here and 41.49 for CA25F. No run was stopped or skipped. Ranges and allocation are in [`times.txt`](../../agda/ca27p/times.txt), the counts in [`recorded.txt`](../../agda/ca27p/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca27p/raw.csv).

## 6. Limits

- **A plan's blocks are listed one by one.** Their number can double with each split.
- **Each block is solved apart,** though neighbours share the bits of their splits and the earlier decisions.
- **Rows only, not tuples.** If only some positions are shown, two rows can show the same tuple. Counting those is CA26D's and CA27F's subject.
- **CA19B's own conditions for repeated keys are used.** CA26E's shorter ones would do as well, and nothing here depends on the choice.
- The counts of steps are observed, not proved.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the seven modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca27p/run.py record'`, then `measure 7 agda/ca27p/raw.csv` | As in section 5. By hand, not in CI |
| `agda/caf2/run.sh roots $(cat agda/ca27p/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 00ab5f02a4c3d27af90162ce1275743d0e35bfe4` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** section 3, for all cases. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** counts, times and memory. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin.

## 8. Recommendation

1. **Use `chosen` and `number-of`** for the successes of a plan by number, in place of CA25F's `selected`, unless the route is wanted, too. CA25F also gives the route.
2. **Keep CA25F for trees that aren't plans.**
3. **Check blocks from elsewhere** with `checked` before their numbers are used as numbers of rows.
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
