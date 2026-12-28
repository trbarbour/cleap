# Report: step CA32D (a smaller upper limit for a union, from any number of earlier blocks)

28 December 2026 · Claude for Timothy Barbour · Brief: CA32D in `doc/TASK-AGDA-CA32.md` (PR 1315) · Builds on [CA31D](REPORT-CA31D.md) and [CA30R](REPORT-CA30R.md) · Trace [`doc/trace/CA32D.md`](../trace/CA32D.md) · Base `be9e3a710e05983cd126d2d6187236abf04083e6` · Sources [`agda/clients/CA32D/`](../../agda/clients/CA32D), [`agda/test/refused/CA32D/`](../../agda/test/refused/CA32D), [`agda/ca32d/`](../../agda/ca32d)

## 1. Answer

**The discount is proved for every choice of earlier blocks,** under CA31D's condition on a ledger (`Sound`). With the same ledger and plan the upper limit is never above CA31D's.

**It is the number when every pair and triple is solved and no tuple is in more than three blocks.** The order of the blocks doesn't matter for that.

**Two choices can be called.** `with-everyone` takes all earlier blocks. `with-gaining` takes one block after the other, and only if it brings more than it shares with those already taken. The second is proved never to give a higher limit than the first with the same ledger and plan, and it costs about the same.

| Blocks | The number | CA31D | All earlier | Those that gain | Solves more than CA31D |
| --- | --- | --- | --- | --- | --- |
| **20 rows and 20 columns** | 2,160 | 2,502 | **2,160** | **2,160** | 0 |
| 5 rows and 7 columns, each column five times | 733 | 751 | 733 | 733 | 0 |
| 14 + 13 + 13 planes of a cube, pairs only | 4,078 | 9,200 | 9,200 | 4,432 | 0 |
| The same, triples too | 4,078 | 9,200 | 4,078 | 4,078 | 2,184 |
| Ten bits, each block says that one is 1 | 1,023 | 1,792 | 1,792 | 1,792 | 0 |

**Triples are the price, where they are needed.** For the planes they take the time from 48 ms to 159. For the table none is needed: two rows share nothing, so the pairs say that the triple is empty.

## 2. How it works

X is a block, and A₁ … Aₖ are the earlier ones chosen for it. What X shares with any of them is at least

> Σ |X∩Aᵢ| − Σ |X∩Aᵢ∩Aⱼ|, the second sum over all pairs i < j

A tuple that r of them have counts r − r(r−1)/2 times, which is at most 1. So it is safe to take **low** numbers in the first sum and **high** ones in the second. Each sum is made in full before the subtraction, since numbers here stop at 0.

For each block the largest of 0, CA31D's discount and this one counts. They are never added up: they speak of the same tuples.

**More triples.** CA31D's way runs first, with the whole allowance. What it leaves goes to the triples of the choice whose number isn't certain yet, block by block, until the limits meet. The plan stays the same.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **The discount is safe for every choice,** also one that depends on the ledger | `gain-fits`, `most-fits`, `savings-fit` |
| **So the number is between the limits, after any questions in any order** | `many-enclosed`, `after-questions` |
| The same for the program, with every allowance | `solve-around`, `union-within` |
| **Never above CA31D's limit with the same ledger and plan,** for every choice and without a premise about the ledger | `no-less-saved`, `no-higher` |
| The program is never worse than CA31D's with the same allowance | `solve-within`, `never-worse` |
| **Those that gain are never worse than all,** with the same ledger and plan | `gaining-gains`, `gaining-no-higher` |
| **It is the number** if all pairs and triples of the plan are solved and no tuple is in four blocks, for both choices | `three-each-exact`, `gaining-each-exact` |
| Every solve is paid for, and there are no more than allowed | `solve-reaches` |

The proof counts nothing anew. What X shares with the chosen blocks is a family of blocks of its own, and the discount is CA29D's lower limit for it. A choice is a list of answers, one for each earlier block, so no block can be taken twice.

**Not proved:** that those that gain are the best choice, and that the triples solved are the fewest. Section 5 compares the first.

## 4. Controls

All of these hold by `refl`. "Pairs" and "all" say what is solved. The three limits are CA31D's, all earlier blocks', and that of those that gain.

| Blocks | The number | Solved | Limits | Name |
| --- | --- | --- | --- | --- |
| **Four times the same image** | 2 | All | 2, 2, 2 | `same-images` |
| **A row across three disjoint columns** | 13 | Pairs | 14, 13, 13 | `crossed` |
| Three rows and three columns | 15 | Pairs | 18, 15, 15 | `nine-crossings` |
| **Three blocks share different tuples with a fourth** | 5 | Pairs | 7, 7, 7 | `unsolved` |
| | | One triple missing | 6, 6, 6 | `one-missing` |
| | | All | 6, 5, 5 | `unsolved` |
| Three columns and a row, the first column three times | 13 | All | 14, 14, 13 | `chosen` |
| Four bits, each block says that one is 1 | 15 | All | 16, 16, 16 | `in-all-four` |

**For four equal images the new discount is 0,** 6 less 6. CA31D's one earlier block already holds everything, so keeping the old discount matters.

**CA31D's two families that pairs and triples can't tell apart** still get 7 to 8 (`undecided`), as they must.

`one-solve-more` shows the program with an allowance: with 10 solves CA31D says 14 to 15, and this step 14 to 14.

**Wrong on purpose:**

| Wrong | What happens | Name |
| --- | --- | --- |
| **The two discounts are added** | The limit is 1, and the number is 5 | `added-fails`, refused `Added` |
| Low numbers of the triples are taken off | The limit is 8, and the number is 15 | `certain-fails` |
| The limit is claimed before the triples are solved | It is still 7 | Refused `Unsolved` |
| Exactness is claimed with a tuple in four blocks | The limit is 16, and the number is 15 | Refused `FourTimes` |

Each has a right neighbour next to it. 14 faults planted in `Many.agda` were each refused by a proof or a control.

## 5. Compared with exhaustive counts

**Agrees with the review.** All 1,048,576 families of five subsets of four things, in the order given, with everything solved:

| | CA31D | All earlier | Those that gain |
| --- | --- | --- | --- |
| The limit is the number | 1,035,952 | 1,046,992 | 1,047,616 |
| It is below the number | | 0 | 0 |

All earlier blocks are better than CA31D for 11,040 families, the review's count. Those that gain are better than all for 624 more, and never worse.

**Blocks with real conditions.** [`run.py`](../../agda/ca32d/run.py) lists the rows of each block of 9,697 families with up to seven blocks. The number is between the limits for every allowance, 312,184 in all. It also works out every choice from the sets, along the plan that the program names:

| With everything solved | Families |
| --- | --- |
| CA31D's limit isn't the number | 687 |
| All earlier blocks' isn't | 316 |
| That of those that gain isn't | 163 |
| That of the best choice for each block isn't | 149 |

The best choice is better than those that gain in 17 families. It needs up to 2ᵏ choices for k earlier blocks. The programs themselves, with enough solves, don't end at the number in 687, 316 and 162 families. In the remaining families the plan's other questions, or tuples in four blocks, leave a gap that no choice closes. The families are made to overlap, so the shares say nothing about real queries.

## 6. Counted and measured

Counted by GHC. "High" is how often a high number of a triple is asked for, one lookup each. Median of seven rounds in ms for the whole process.

| 40 blocks | Allowed | Way | Upper limit | Solves | High | Cells | ms |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 20 rows and 20 columns | 780 | CA31D | 2,502 | 780 | 57 | 31,367 | 32.4 |
| | | All | 2,160 | 780 | 3,686 | 36,556 | 35.5 |
| | | Gain | 2,160 | 780 | 7,296 | 40,166 | 35.3 |
| 14 + 13 + 13 planes | 780 | CA31D | 9,200 | 780 | 78 | 32,130 | 32.3 |
| | | All | 9,200 | 780 | 11,207 | 52,399 | 39.8 |
| | | Gain | 4,432 | 780 | 13,781 | 55,610 | 41.1 |
| | All | CA31D | 9,200 | 962 | 78 | 47,964 | 47.6 |
| | | All | 4,078 | 3,146 | 20,826 | 167,525 | 159.2 |
| | | Gain | 4,078 | 3,146 | 29,172 | 214,273 | 175.7 |

**Where CA31D's limits meet, nothing is added:** paths, rings, 2 rows and 38 columns, and the same image 40 times have the same solves and lookups.

**The cost of the high numbers.** With pairs only, up to 7,300 of them take 3 ms and 4.5 MB of allocation for the table, 6%. Where a high number has to come down, each triple is a solve: 2,184 for the planes, 111 ms and 426 MB of allocation. In exchange the limit falls from 9,200 to the number.

**With no solve allowed the limits are the same,** and 2,340 more cells are looked up, for up to 1 ms.

**Times are rough.** The machine was shared, and single rounds vary by a quarter to a half around the median. An earlier run with seven rounds, which isn't kept, had mostly higher medians, by up to 40%, with the same picture. Differences under 5 ms for 40 blocks aren't safe by themselves. Counts and allocation are the same in each run.

Times come from GHC's runtime, after a warm-up, interleaved, with a new process each time. Starting and stopping take 1.1 ms. Live data, the largest seen with frequent collections, are at most 1.64 MB. Limits of 60 s and 2 GB weren't reached. Every output was compared, and checked against a number worked out by hand. Ranges are in [`times.txt`](../../agda/ca32d/times.txt), counts in [`recorded.txt`](../../agda/ca32d/recorded.txt), samples in [`raw.csv`](../../agda/ca32d/raw.csv).

## 7. Limits

- **A tuple in four or more blocks can leave a gap,** also with everything solved. For ten bits nothing is won.
- **All earlier blocks can be a bad choice.** For the planes with pairs only, the unsolved triples take off everything. Those that gain avoid most of it.
- **The lower limit isn't touched.** For the planes it stays at 4,006 when the upper one is the number.
- **One solve more can make the upper limit larger,** as in CA31D, because the plan changes.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca32d/run.py check'`, and `measure 7 agda/ca32d/raw.csv` | As in sections 5 and 6. By hand, not in CI |
| `mypy --strict agda/ca32d/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca32d/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base be9e3a710e05983cd126d2d6187236abf04083e6`, `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Use `Blocks.with-gaining`** where CA31D's `Blocks.tighter` is used now for an upper limit. It is never worse for the same allowance.
2. **For CA32R:** take the discount as a function of the ledger (`upper-with if-gaining`), which needs no solve of its own. Pay for triples only while they can still change an upper limit.
3. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
