# Report: step CA30H (routes for a batch of selected rows)

27 December 2026 · Claude for Timothy Barbour · Brief: CA30H in `doc/TASK-AGDA-CA30.md` · Trace [`doc/trace/CA30H.md`](../trace/CA30H.md) · Base `087b1f369ed54d39dcb70968ec6951830119a4de` · Sources [`agda/clients/CA30H/`](../../agda/clients/CA30H), [`agda/test/refused/CA30H/`](../../agda/test/refused/CA30H), [`agda/ca30h/`](../../agda/ca30h)

## 1. Answer

**Yes: a list of numbers can be answered in one pass, and the result is CA29G's selection applied to each number** (`batch-exact`). The answers stand in the caller's order. A number may occur twice, and a number past the end gives nothing in its place. This holds for every request, all earlier decisions and every fuel.

**It pays when the rows are close together, and not when they are far apart.** 64 keys, 256 numbers, medians in ms for the whole process:

| Numbers | 32 blocks of 4 draws: one by one | Together | 4 blocks of 62 draws: one by one | Together |
| --- | --- | --- | --- | --- |
| 256 neighbours, in no order | 65.1 | **36.5** | 174 | **118** |
| 256 times the same one | 63.9 | **27.4** | 172 | **98.7** |
| 256 far apart | **65.3** | 69.8 | **173** | 183 |
| 256 past the end | 18.2 | **5.2** | 6.4 | **3.2** |

Far apart, the batch also keeps more in memory: 15.9 MB instead of 0.6.

The definitions and theorems are in the verified core. No axiom, no change to earlier modules.

## 2. How it works

**Questions are divided, and the answers are put back.** A division sends each question of a list to the left or to the right. Each side is answered as a list of its own. `woven` then goes through the original list and takes each answer from its side. So nothing is sorted, and no number carries its place with it. The type `Answers R qs` has exactly one answer for each question of `qs`, so an answer can't be lost, and there is no case for a missing one.

It is used twice:

1. **Rows.** CA27P finds a row by counting, at each unknown, the rows with `false`. Here this count is made once for all numbers that agree so far. Numbers below it go left, the others go right with the count subtracted.
2. **Routes.** CA20C's `fate` follows the plan's tree under one assignment. Here the tree is followed for a list of them. At an open draw they are divided by their bit for that key. The earlier decisions and the fuel are the same for all that are still together.

A side that nobody asks for isn't made (`if-asked`).

## 3. What is proved

For every plan, request, list of earlier decisions, fuel and list of numbers:

| Statement | Name |
| --- | --- |
| **The batch is CA29G's `routed`, mapped over the numbers,** for any solved blocks | `batch-exact` |
| For the plan's own blocks: the search's own successes with these numbers, route included, without coverage | `batch-successes` |
| With coverage: what CA25F selects for each number | `batch-CA25F` |
| Rows alone: CA27P's `chosen` for each number | `rows-each` |
| Ends alone: CA20C's `fate` for each assignment, halted ones included | `fates-each`, `replays-each` |
| Dividing and putting back changes nothing: each question gets what its side gives it | `divided-each` |

## 4. Controls

Each has its results written by hand.

| Case | Name |
| --- | --- |
| No number, one, and one past the end alone | `fewest` |
| **Seven numbers in no order, one of them twice, two past the end between them** | `in-any-order` |
| Two rows with one route, and another row between them | `one-route` |
| Too little fuel for two of the paths. The rows that are left have other numbers | `stopped` |
| A key decided before | `decided-before` |
| **One unit of fuel: of two rows, one path ends in time and the other is cut** | `cut-for-one` |

**Two wrong ways to share,** each with a passing neighbour and a file that Agda must refuse:

| Wrong | Refuted by | Right where |
| --- | --- | --- |
| **Each row is taken as decided before the search.** Then the cut path in `cut-for-one` returns a value, and no draw is on a route | `preset-fails`, `Preset` | The row was in fact decided before |
| The answers of the two sides stay in two heaps | `heaped-fails`, `Heaped` | The caller asked for the left ones first |

**Tested by hand, not in CI.** Seven faults were put into copies of `Batch`, and Agda refused the proofs each time: the count not subtracted, the two sides of a draw exchanged, a cut path called lost, a drawn key forgotten below its draw, one unit of fuel too many, the blocks of the `false` side used on the other one, and the first question of a list asked twice.

## 5. Compiled

[`agda/ca30h/run.py`](../../agda/ca30h/run.py) compares the program with CA29G's independent account in Python, which makes every assignment and follows it on its own. **5,760 queries with 23,040 numbers agree,** for rows with routes and without, together and one by one. In 3,679 a number occurs twice, in 3,194 one past the end stands between two others, and in 1,112 some row is kept out by the fuel alone. The wrong preset rows are noticed in 2,456 queries.

**What one request does,** with 64 keys, by GHC's own counting. "Labels" are the labels of blocks looked through to find rows. "Draws" are the steps of the replays, a shared one counted once.

| Blocks | Numbers | Labels, one by one | Together | Draws, one by one | Together |
| --- | --- | --- | --- | --- | --- |
| 32 of 4 draws | 1 | 4,026 | 2,047 | 9 | 9 |
| | 32 neighbours | 128,848 | 6,207 | 288 | 159 |
| | 32 far apart | 128,847 | 60,469 | 288 | 72 |
| | 256 neighbours | 1,030,784 | 8,934 | 2,304 | 255 |
| | 256 far apart | 1,030,767 | 458,229 | 2,304 | 72 |
| 4 of 62 draws | 1 | 634 | 323 | 64 | 64 |
| | 256 neighbours | 162,432 | 2,750 | 16,384 | 703 |
| | 256 far apart | 162,415 | 73,765 | 16,384 | 14,288 |

- **For one number the batch looks through half as many labels.** CA27P's `narrow` writes the list of the `false` side twice, once to count it and once to go on with it. Compiled Agda then makes it twice. Here it is made once. So for numbers far apart, nearly all of the saving in labels comes from this, and not from the batch.
- **A shared draw saves the look for its key among the decisions.** Each row is still asked for its own bit at each draw, which goes through the row. That is why 703 draws instead of 16,384 save only a third of the time.

**Times.** Seven rounds after a warm-up, interleaved, a new process each time. Medians in ms for the whole process.

| Blocks | Numbers | Rows, one by one | Rows, together | With routes, one by one | With routes, together |
| --- | --- | --- | --- | --- | --- |
| 32 of 4 draws | 1 | 4.56 | 4.60 | 4.80 | 4.77 |
| | 32 neighbours | 9.43 | 6.31 | 12.7 | 8.96 |
| | 32 far apart | 9.41 | 9.43 | 12.7 | 12.1 |
| | 256 neighbours | 39.2 | 17.7 | 65.1 | 36.5 |
| | 256 far apart | 39.2 | 49.0 | 65.3 | 69.8 |
| 4 of 62 draws | 1 | 3.00 | 3.03 | 4.07 | 3.85 |
| | 32 neighbours | 11.4 | 11.3 | 28.1 | 20.6 |
| | 32 far apart | 11.4 | 12.7 | 28.1 | 25.4 |
| | 256 neighbours | 55.0 | 55.7 | 174 | 118 |
| | 256 far apart | 54.6 | 63.2 | 173 | 183 |

Starting and stopping alone take 0.45 ms. Each answer is printed with its bits, which is part of every time. The largest live data are 15.9 MB together, for 256 rows far apart, and 0.57 MB one by one. No run was stopped or skipped. Ranges and allocation are in [`times.txt`](../../agda/ca30h/times.txt), the counts in [`recorded.txt`](../../agda/ca30h/recorded.txt), and the raw samples in [`raw.csv`](../../agda/ca30h/raw.csv).

## 6. Limits

- **All answers are made together.** A client that reads only the first ones should ask for them alone.
- **Rows far apart gain nothing,** and cost memory, because all groups are open at the same time.
- **A repeated number shares the work, but not the last steps:** its route is still written once for each time it is asked for.
- **How much is shared is counted, not proved.**

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the two refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca30h/run.py record'`, then `measure 7 agda/ca30h/raw.csv` | As in section 5. By hand, not in CI |
| `mypy --strict agda/ca30h/run.py` | Passed |
| `agda/caf2/run.sh roots $(cat agda/ca30h/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 087b1f369ed54d39dcb70968ec6951830119a4de` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Proved:** section 3, for all cases. **Tested:** section 4 by computation inside Agda, the first part of section 5 on finite cases. **Observed in compiled code:** counts, times and memory. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.

No module of this step declares a primitive or binds a builtin.

## 8. Recommendation

1. **Use `routed-all` for a page of neighbouring rows, or for a list with many repeats.** Otherwise map CA29G's `routed`.
2. **Write CA27P's `false` side once** if CA27P is changed for another reason. The definitions would be equal.
3. **Change nothing shared now.**

No decision of Tim's is needed for this step to land.
