# Report: step CA35K (payments from a second source)

30 December 2026 · Claude for Timothy Barbour · Brief: CA35K in `doc/TASK-AGDA-CA35.md` (PR 1507) · Builds on [CA34S](REPORT-CA34S.md) and [CA34K](REPORT-CA34K.md) · Trace [`doc/trace/CA35K.md`](../trace/CA35K.md) · Base `7e6261fac493e606c37f0c6597398a549b8a5fa4` · Sources [`agda/clients/CA35K/`](../../agda/clients/CA35K), [`agda/test/refused/CA35K/`](../../agda/test/refused/CA35K), [`agda/ca35k/`](../../agda/ca35k)

## 1. Answer

**A second source can pay beside CA34S's client, and no question is ever paid twice.** This holds for any order of turns, any queue and any order of members. CA34S isn't changed. The queue asks the client's own test before each payment, and that is enough.

**What is free is dropped, whoever made it free.** If the client finds that two members of a queued triple share nothing, the triple is read once and not paid.

**One thing in the shared ledger is a trap for a second source.** It keeps a triple under one order of its members. The test for "already paid" looks under all six orders, but the limits look under one, which depends on their plan. So a triple that the queue paid in another order is never paid again, and the limits may never see its number.

| 9,698 small families, the queue first | Paid | Limits wider than for the client alone |
| --- | --- | --- |
| The client alone | 45,893 | |
| Answers kept under the queue's order | 74,563 | **1,037 families** |
| Answers kept under all six orders | 74,525 | **0** |

The mend needs no solve, only five more entries. Both ways are proved right.

**A queue seldom saves anything.** It mostly costs more solves, because it pays for triples that the client would never need. If the queue waits until the client has its pairs, the extra cost nearly goes away.

## 2. How it works

A state has CA34S's client, a queue, and the list of what was paid. A turn is one of three:

| Turn | What happens |
| --- | --- |
| So many solves for the client | CA34S's client goes on as usual |
| So many solves for the queue | It is read from the front. A question that tells nothing is dropped, which is a wasted read. The next one that tells something is paid |
| An offer | More questions go to the end of the queue |

After a payment from the queue the client goes on from the same place with the new ledger. It reads its limits again, and asks again whether the question for which it waits is still worth a solve. Nothing is read when the number is known.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **No two paid questions are alike,** for every client with CA34K's law, any turns and any offers | `paid-once-by-both` |
| The same for CA34S's client, up to the order of the members | `no-repeat`, `no-repeat-from`, `blocks-pay-once` |
| What was known at the start isn't paid | `known-not-paid` |
| A triple is free if two of its members are known to share nothing | `zero-frees` |
| The ledger has the exact answer of each question that is dropped | `dropped-known` |
| **The union's number is always between the limits** | `around`, `union-around` |
| Credit in parts changes nothing, for either source | `first-parts`, `second-parts` |
| Each solve is paid or returned. Each offered question is paid, dropped or still in the queue | `all-spent`, `all-handled` |
| `once` keeps one question for each set of members, and loses none | `once-unlike`, `once-keeps` |
| Keeping an answer under all six orders is like solving it again in each | `each-answer` |

All of these hold for both ways to keep an answer.

**Not proved:** that the limits in the end are never wider than the client's alone. With looks between the rounds only, no family had wider ones. With a look after each solve 1 or 2 of 9,698 had.

## 4. Closed cases

The families are CA33D's six planes and two of four blocks. All cases hold by `refl`, each with the whole list of what was paid.

| Case | Paid | Name |
| --- | --- | --- |
| The client first | 21, and the queue isn't read | `client-first` |
| **The queue first** | 23, since two of its four triples have parallel planes | `queue-first` |
| **The client's pairs, then the queue** | 21, and those two triples are dropped | `zero-found-later` |
| The queue pays the triple for which the client waits, in another order | 21 | `waited-for` |
| One triple in all six orders | 1, with 5 wasted reads | `six-orders` |
| Two groups with three common members | 7 of 8 | `in-both-groups` |
| The parallel planes known at the start | Nothing known is paid | `known-before` |
| Credit in five parts, and a queue filled late | The same | `in-parts`, `filled-late` |
| No number can be reached | 10 of 10, and the solves that are left come back | `no-number` |
| **Four blocks that show 7 rows.** One order | The same 10 solves end with 6 to 8 | `kept-in-one-order` |
| All orders | They end with 7 | `kept-in-all-orders` |

**Refused:** a second payment in another order (`AgainInOtherOrder`), a payment for a free triple (`FreeIsPaid`), the same cost whoever comes first (`TurnsMatter`), and the number 7 with one order (`OneOrder`). Each has a passing neighbour. Sixteen faults planted in `Beside.agda`, `Queue.agda` and `Record.agda` were each refused, fifteen by a proof and one by a closed case.

## 5. Compared with an independent account

[`run.py`](../../agda/ca35k/run.py) keeps its own ledger from the rows of the blocks. For 9,698 families of up to 7 blocks it predicts each payment and each wasted read of the queue, and checks that each question the client pays tells something. All agreed, also for turns by chance with offers between them, and for each credit in two parts.

All groups of four were offered, with looks between the rounds and answers kept under all orders:

| Turns | Paid | Queue reads wasted | Families that pay more than alone | Fewer |
| --- | --- | --- | --- | --- |
| The client alone | 45,893 | | | |
| The queue first | 74,525 | 166,358 of 203,484 | 4,268 | 0 |
| One solve each in turn | 62,037 | 115,963 | 4,226 | 4 |
| **The client's pairs, then the queue** | **46,300** | 31,067 | 312 | 68 |

**Offering each set of members once saves only reads, never solves:** 9,649 wasted and not 31,067.

## 6. Counted and measured

Up to 500 groups of four by chance, so up to 2,000 questions in the queue, with repetitions. The client looks after as many solves as there are further blocks. Answers are kept under all orders. Cells are entries looked up in the ledger. All numbers are in [`recorded.txt`](../../agda/ca35k/recorded.txt).

| Request | Turns | Paid | Queue reads wasted | Limits read | Cells | ms: median (range) | Allocated MB | Live MB |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 14 + 13 + 13 planes | The client alone | 2,899 |  | 76 | 1,401,881 | 767.36 (753.23-1044.63) | 843.79 | 0.99 |
|  | The queue first | 2,899 | 1,553 | 500 | 2,256,270 | 1241.36 (1235.98-1293.18) | 1215.15 | 1.52 |
|  | Pairs, then the queue | 2,899 | 1,607 | 448 | 6,881,550 | 3482.61 (3401.84-3602.25) | 2437.67 | 1.66 |
|  | In turn | 2,899 | 1,553 | 490 | 5,367,839 | 2694.80 (2616.44-3031.95) | 1761.82 | 4.66 |
| 40 lines in five directions | The client alone | 2,717 |  | 75 | 873,215 | 423.70 (414.07-525.61) | 589.80 | 0.57 |
|  | The queue first | 3,579 | 533 | 1,527 | 4,170,212 | 1776.36 (1759.93-1896.10) | 1910.71 | 1.85 |
|  | Pairs, then the queue | 2,666 | 1,446 | 612 | 6,291,055 | 2940.72 (2867.47-3574.43) | 3682.07 | 1.23 |
|  | In turn | 2,880 | 1,232 | 809 | 6,887,071 | 2959.87 (2896.71-3057.36) | 3432.55 | 5.44 |
| 40 blocks with two images | The client alone | 58 |  | 3 | 17,068 | 12.41 (11.92-22.99) | 22.09 | 0.61 |
|  | The queue first | 448 | 1,606 | 393 | 953,528 | 370.41 (362.23-390.92) | 432.56 | 1.28 |
|  | Pairs, then the queue | 58 | 0 | 3 | 17,068 | 14.88 (14.04-23.12) | 28.57 | 1.27 |
|  | In turn | 77 | 103 | 41 | 234,427 | 78.08 (73.89-150.65) | 82.03 | 2.03 |
| 40 blocks in a path | The client alone | 39 |  | 2 | 9,858 | 29.96 (29.20-34.07) | 94.37 | 2.09 |
|  | The queue first | 39 | 1,996 | 2 | 29,818 | 41.63 (38.43-70.86) | 101.03 | 2.74 |
|  | Pairs, then the queue | 39 | 0 | 2 | 9,858 | 35.61 (34.56-50.46) | 100.70 | 2.74 |
|  | In turn | 39 | 1,996 | 2 | 29,818 | 42.54 (37.46-57.62) | 105.46 | 3.38 |
| 10 blocks with one bit each | The client alone | 165 |  | 40 | 55,798 | 17.63 (16.19-23.79) | 29.16 | 0.11 |
|  | The queue first | 165 | 720 | 130 | 34,757 | 15.55 (14.83-19.90) | 33.22 | 0.21 |
|  | Pairs, then the queue | 165 | 720 | 132 | 91,527 | 28.48 (27.63-32.61) | 37.01 | 0.22 |
|  | In turn | 165 | 757 | 95 | 69,791 | 23.52 (23.00-31.46) | 34.81 | 0.38 |

**The queue's reads are cheap. The client's reads of its limits are what costs.** Each payment from the queue makes the client read them again, since its answer can matter to them. So the queue costs 2.7 s more for the planes after the client's pairs, though both pay the same number of solves.

Seven rounds after a warm-up, interleaved, on a quiet machine, for the whole process. Starting and stopping takes 0.8 ms. Live memory is the largest seen in one more run with frequent collections. No run was stopped or left out. Raw samples: [`raw.csv`](../../agda/ca35k/raw.csv), and all lines: [`times.txt`](../../agda/ca35k/times.txt). These are single programs on one machine, and not formal bounds.

## 7. Limits

- **The queue has triples only.** Pairs could be queued, and the theorems cover them, but the comparison doesn't.
- **An order of turns is given from outside.** Nothing here chooses a good one.
- **"Paid" means solves,** as in CA34K. The queue's own reading isn't paid for, only counted.
- **Whether the landed clients ever ask in an order that their limits don't read** isn't examined here. They choose their questions from the plan of their limits.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the seven modules and the four refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca35k/run.py record'`, and `measure 7 agda/ca35k/raw.csv` | As in sections 5 and 6. By hand, not in CI |
| `mypy --strict agda/ca35k/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca35k/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 7e6261fa…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Give a second source the client's own test,** and no table of its own.
2. **Keep its answers under all orders of the members.** Otherwise limits can be lost without a sign.
3. **Let the client's pairs go first,** and try to look at the limits once after several payments from the queue, not after each. That is a proposal, not measured here.
4. **Don't remove repetitions beforehand.** For 2,000 questions `once` takes 1.0 to 1.1 s and 2,500 MB of allocation by itself, since it compares each question with all others. The client drops the repetitions anyway, at a few lookups each.
5. **Change nothing shared.** If a later step lets several sources write into CA30R's ledger, its reader for the limits should look under all orders.

No decision of Tim's is needed for this step to land.
