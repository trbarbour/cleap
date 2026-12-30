# Report: step CA36F (fourth intersections in groups that share a triple)

30 December 2026 · Claude for Timothy Barbour · Brief: CA36F in `doc/TASK-AGDA-CA36.md` (PR 1571) · Builds on [CA35F](REPORT-CA35F.md), [CA35R](REPORT-CA35R.md), CA27F and CA19G · Trace [`doc/trace/CA36F.md`](../trace/CA36F.md) · Base `001d878051e87f7514eb0b44309bd2989dde4260` · Sources [`agda/clients/CA36F/`](../../agda/clients/CA36F), [`agda/test/refused/CA36F/`](../../agda/test/refused/CA36F), [`agda/ca36f/`](../../agda/ca36f)

## 1. Answer

**Grouping pays as soon as requests share a triple.** Sixteen requests with three blocks in common take about a third of the time of sixteen fresh joins. If the common blocks have long chains of hidden names, they take about a seventh.

**Group by frequency, not by a fixed prefix.** Both do the same where the oldest three are common. Where the newest three are common, the prefix finds nothing and frequency finds one group. Finding the groups by frequency costs at most 9 MB of allocation here, of 260 MB, and no time that could be told apart.

**Groups of one waste nothing here.** The brief expected disjoint requests to lose. They didn't: solving a triple first and then its fourth block takes no more conditions than the fresh join, fewer steps in the solver, and 12 to 32% less allocation. So `without-single` isn't worth having.

**No plan can change a reply.** That is one theorem, for every plan.

## 2. How it works

| Part | What it does |
| --- | --- |
| `Plan` | Groups of requests. In each request the common three come first |
| `by-prefix` | Groups by the three oldest blocks |
| `by-frequency` | Each request goes to the one of its four triples that most requests have |
| `without-single` | Leaves out groups of one |
| `solved-in` | Solves a group's triple once with CA35F, and restricts each fourth block to it |
| `batch` | Gives the replies in the order of the requests |

**Each answer is kept under the four blocks that it was worked out for,** in one order. A request without an answer gets a fresh join. So the plan isn't trusted, and a request that comes again, or with its members in another order, is looked up.

**One solved triple is alive at a time.** Each number is worked out before the next one is begun. The compiled program is lazy, and would otherwise keep every triple until its numbers are read.

## 3. What is proved

For every family, every plan and every list of requests:

| Statement | Name |
| --- | --- |
| **The replies are those of fresh joins, in the order of the requests, repetitions included** | `batch-right` |
| Four blocks share as many tuples in any order of members that `tidy` makes | `tidy-fresh` |
| Two requests with the same key are the same | `one-four` |
| Each answer in the table is right | `solved-sound` |

That a plan groups well is not proved. Closed cases and the account show it.

## 4. Closed cases

All hold by `refl`, with six small blocks.

| Case | Result | Name |
| --- | --- | --- |
| Five requests, one three times | 1, 2, 1, 2, 2 by both plans | `in-order` |
| Three requests with the newest three in common | Groups of 1, 1, 1 by prefix. One group of 3 by frequency | `frequency-finds-it` |
| Three requests with no common triple | Three groups of one, or none | `nothing-shared` |
| A pair and a single request, without single groups | The pair stays | `pair-stays` |
| A plan about other requests | The replies stay right | `other-plan` |
| A triple that shares nothing | 0 for each | `none-shared` |

**Refused:** one reply less for a repeated request (`Once`), and a wrong number in the table (`WrongAnswer`). Each has a passing neighbour. Of seven faults planted in `Batch.agda` five were refused at once. Two only made plans worse, and no check saw them. `pair-stays` and `ways-tidy` were added, and refuse them.

## 5. Compared

**30,857 requests agree with an account that lists the rows,** on 4,000 random families of 4 to 8 blocks, each in five ways. The requests come in any order of members, and a quarter of them come again. The sizes of the groups agree with groups that the account forms by itself: 14,268 by prefix and 11,310 by frequency.

## 6. Counted

Each block shows 63 positions, unless it says otherwise. "Steps" are steps along names in CA13H's store.

| Requests | Way | Triples solved | Fresh joins | Conditions | Steps |
| --- | --- | --- | --- | --- | --- |
| 16, the oldest three in common | Fresh | 0 | 16 | 3,088 | 299,656 |
| | Either plan | 1 | 0 | 1,153 | 41,785 |
| 16, the newest three in common | Prefix | 16 | 0 | 3,088 | 167,576 |
| | Frequency | 1 | 0 | 1,153 | 41,785 |
| The first 16, each three times | Fresh | 0 | 48 | 9,264 | 898,968 |
| | Either plan | 1 | 0 | 1,153 | 41,785 |
| One | Fresh | 0 | 1 | 193 | 18,721 |
| | Either plan | 1 | 0 | 193 | 10,465 |
| 8 without a common block | Fresh | 0 | 8 | 1,544 | 150,312 |
| | Either plan | 8 | 0 | 1,544 | 84,264 |
| All 70 fours of 8 blocks | Fresh | 0 | 70 | 13,510 | 1,311,010 |
| | Either plan | 35 | 0 | 8,995 | 439,499 |
| 16, three long hidden blocks in common | Fresh | 0 | 16 | 5,812 | 1,058,515 |
| | Either plan | 1 | 0 | 457 | 64,270 |
| 16, an empty triple in common | Fresh | 0 | 16 | 3,072 | 296,448 |
| | Either plan | 1 | 0 | 129 | 8,385 |

[`recorded.txt`](../../agda/ca36f/recorded.txt) has all ten loads and five ways.

## 7. Times

A whole process that answers the same line five times: the median of seven rounds in mixed order after a warm-up. The machine was noisy, and ranges often overlap. The allocation is the steadier number.

| Requests | Fresh, ms | Prefix, ms | Frequency, ms | Allocated, MB: fresh, prefix, frequency |
| --- | --- | --- | --- | --- |
| 16, the oldest three in common | 221 | 70 | 76 | 779, 246, 249 |
| 16, the newest three in common | 173 | 189 | 61 | 779, 680, 246 |
| The first 16, each three times | 543 | 65 | 68 | 2,284, 251, 260 |
| One | 17 | 17 | 16 | 53, 46, 46 |
| 8 without a common block | 129 | 117 | 101 | 422, 374, 375 |
| The same, with long hidden names | 444 | 433 | 401 | 1,707, 1,154, 1,156 |
| All 70 fours of 8 blocks | 781 | 441 | 431 | 3,304, 1,856, 1,861 |
| 16, three long hidden blocks in common | 303 | 46 | 43 | 1,637, 128, 131 |
| 16 long hidden blocks, three short in common | 164 | 146 | 157 | 369, 320, 322 |
| 16, an empty triple in common | 97 | 20 | 23 | 501, 42, 45 |

**Live data doesn't tell the ways apart.** The most is 1.05 MB for sixteen fresh joins and 1.06 for one group. For one request it is 0.42 and 0.5 MB, which is about the size of a kept triple.

**Where little is saved, the fourth blocks are the expensive ones.** With long hidden names in the sixteen fourth blocks and not in the common three, the allocation falls by 13% only.

[`times.txt`](../../agda/ca36f/times.txt) has the ranges and the other ways, and [`raw.csv`](../../agda/ca36f/raw.csv) the samples.

## 8. Limits

- Frequency is greedy: each request goes to its most frequent triple. For all 70 fours of 8 blocks it finds 35 triples, as the prefix does. The best cover wasn't looked for.
- The gain for groups of one was seen for these blocks. It is no theorem.
- Here every request is known beforehand. A client that asks one after the other, with a budget, is CA36R.
- `run.py` is run by hand. CI checks the modules and the two refused files.

## 9. Commands

| Command, in `agda/` | Result |
| --- | --- |
| `bash caf2/run.sh roots $(cat ca36f/roots.txt)` | Accepted |
| `python3 -B caf3/gate.py inventory --base 001d8780…` | Accepted |
| `nix-shell toolchain.nix --run 'python3 ca36f/run.py check'` | The recorded text. Building takes a few minutes, the comparison 15 s |
| `nix-shell toolchain.nix --run 'python3 ca36f/run.py measure 7 raw.csv'` | `times.txt` |
| `mypy --strict ca36f/run.py` | No issues |
