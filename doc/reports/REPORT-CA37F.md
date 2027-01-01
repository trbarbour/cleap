# Report: step CA37F (a cheap look for five blocks that share a tuple)

31 December 2026 · Claude for Timothy Barbour · Brief: CA37F in `doc/TASK-AGDA-CA37.md` (PR 1637) · Builds on [CA36E](REPORT-CA36E.md) and [CA36R](REPORT-CA36R.md) · Trace [`doc/trace/CA37F.md`](../trace/CA37F.md) · Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1` · Sources [`agda/clients/CA37F/`](../../agda/clients/CA37F), [`agda/test/refused/CA37F/`](../../agda/test/refused/CA37F), [`agda/ca37f/`](../../agda/ca37f)

## 1. Answer

**The numbers of pairs and triples are often enough to see that five blocks share a tuple,** before any four is solved. Then the sum with fours can't give the number, so the fours needn't be paid.

**On CA36R's held-out families this finds 773 of the 905 that have such a tuple.** It saves 15,135 of the 17,324 fours. Of the 1,224 weighted cases on three bits it finds 984.

**No number is lost.** In all 773 the count with all fours ends without a number too. In 73 of them the limits stay wider, by at most 4. The mean width is 3.10 where the look stops the count, and 2.98 with all fours.

**A look with two blocks as anchor is enough.** Whatever one block shows, two blocks show too. That is proved. Three blocks see 902, but that needs the fours.

**It costs up to a quarter where there is nothing to find.** For 12 separate rings the count takes 332 ms with the look and 267 ms without. For 200 of the open families it takes 495 ms instead of 620.

## 2. The rule

Let P be what one, two or three blocks share, the anchor. Take m further blocks, five in all. If each tuple of P were missing in one of them, their shares of P would add up to at most (m − 1) · |P|. **What is above that is at least the number of tuples in all five.** Equality says nothing.

For one anchor it is enough to take the m blocks that share most with it. So an anchor costs one reading for itself and one for each further block.

| Anchor | Reads | The others |
| --- | --- | --- |
| One block | Its size, and its pairs | 4 |
| Two blocks | Their pair, and the triples with it | 3 |
| Three blocks | Their triple, and the fours with it | 2 |

Nothing is solved. What isn't known counts as 0 for a further block. An anchor of three without an exact number isn't used, and an anchor that shares nothing is skipped.

`Stops.turn-unless` puts the look into CA36R's turn, between the triples and the fours. The caller names the sizes of the anchors.

## 3. What is proved

For all blocks, and all sound ledgers and answers.

| Statement | Name |
| --- | --- |
| The inequality, with the excess as a lower bound | `General.anchor` |
| A longer anchor has at least the same excess, with exact numbers | `longer-anchor` |
| The five that are found share at least as many tuples as is said, and are five different members | `anchor-right`, `scan-right`, `search-right` |
| With a 0 among the further blocks, and none above the anchor's number, nothing is found | `nothing-unknown` |
| The turn with a look is one of CA36R's turns, with a budget of 0 for fours if five are found. So its limits are safe | `as-a-turn` |
| What that turn finds is right | `five-is-right` |

The inequality doesn't count tuples one by one. It uses CA30R's inequality for two sets inside P, once for each further block.

**Not proved:** that the search finds each excess there is, and that the skipped fours could never have given a number. Both are compared below, with no exception.

## 4. Closed cases

Five blocks on three bits: x = 0, y = 0, z = 0, x = y, and the last one.

| Last block | One | Two | Three | Name |
| --- | --- | --- | --- | --- |
| x = 0 and y = 0 | Found | | | `by-one` |
| x = 0 and z = 0 | Nothing | Found | | `by-two` |
| y = z | Nothing | Nothing | Found | `by-three` |

- **Equality:** a chain of five blocks shares one tuple and isn't found (`missed`). Its twin with the same single, pair, triple and four numbers shares none (`rightly-none`).
- **Equal blocks:** one singleton at five places is found (`five-times-the-same`).
- **Unknown pairs:** nothing is found from none, and an anchor without one of its pairs is of no use (`not-from-nothing`, `another-anchor`).
- **The turn** pays no four in one case, and all five in another (`saved`, `not-saved`).

**Refused:** a five from equality (`EqualityIsEnough`) and from an unknown pair (`FromUnknown`). Each has a passing neighbour.

## 5. Compared

[`run.py`](../../agda/ca37f/run.py) has an account of its own from the rows of each block. It tries each anchor with each choice of the others. For each family and each size the program's largest excess is the account's.

**With all numbers known** the anchors of one, two and three find 249, 1,395 and 1,538 of the 1,541 genuine families among 3,000. These are the review's counts.

**On the inputs that are really open** when the client has ended and all needed pairs and triples are paid:

| 1,114 held-out families | One | Two | Three |
| --- | --- | --- | --- |
| Found, of 905 | 81 | 773 | 902 |
| Anchors tried, stopping at the first | 8,297 | 13,511 | 15,886 |
| Numbers read | 55,137 | 56,949 | 22,712 |
| Anchors tried, looking at all | 8,642 | 29,956 | 60,969 |
| Numbers read | 57,528 | 138,386 | 144,231 |
| Fours not needed, of 17,324 | 1,840 | 15,135 | None: they are paid before |
| Families where the largest excess is above the first | 0 | 79 | 134 |

- **Looking at all anchors** reads more than twice as much for two blocks, and raises the certified number in 79 of 773 families.
- **One and then two** finds and saves exactly what two alone does.
- **Small budgets:** 600 families in five ways each, with much unknown. No reply claims too much.
- The step pays the fours only when all needed pairs and triples are known, so the look comes at that point only.

## 6. Times

A whole process that answers a request five times, or 200 families once: the median of seven rounds in mixed order after a warm-up. Starting takes 1 ms.

| Request | All fours, ms | Look with two, ms | MB, before and with the look | Fours, before and with the look |
| --- | --- | --- | --- | --- |
| The limits meet already | 5.9 | 6.3 | 12, 12 | 0, 0 |
| 4 rings | 21 | 26 | 36, 37 | 4, 4 |
| 12 rings | 267 | 332 | 358, 375 | 12, 12 |
| 16 fours with a common triple | 56 | 67 | 78, 82 | 16, 16 |
| 9 planes that all share | 89 | 90 | 185, 187 | 126, 126 |
| 9 blocks of 4 kinds that all share | 54 | 35 | 70, 31 | 126, 0 |
| 12 blocks of 6 kinds that all share | 284 | 154 | 438, 147 | 495, 0 |
| 200 open held-out families | 620 | 495 | 871, 667 | |

- **Different planes aren't found.** Each halves the others, so the inequality is an equality or less. All 126 fours are paid, as before.
- **Many blocks without a five are the worst case.** The look goes through all pairs, also of blocks far apart.
- Live data is the same or lower.

[`recorded.txt`](../../agda/ca37f/recorded.txt) has the counts, [`times.txt`](../../agda/ca37f/times.txt) the ranges and the other ways, and [`raw.csv`](../../agda/ca37f/raw.csv) the samples.

## 7. Limits, and what follows for CA37R

- The families are random. How often users' unions look like them isn't known.
- After a stop the lower limit is CA36E's with high numbers in the place of the fours. The certified excess isn't added to it here. The review's rule allows it, and that needs CA37E's theorem.
- A caller that wants the narrowest limits should go on: 73 of the 773 families gain up to 4.
- **For CA37R:** use anchors of two only. Look only among blocks that could be in a five. That would remove most of the cost for rings.

`run.py` is run by hand. CI checks the modules and the two refused files.

## 8. Commands

| Command, in `agda/` | Result |
| --- | --- |
| `bash caf2/run.sh roots $(cat ca37f/roots.txt)` | Accepted |
| `python3 -B caf3/gate.py inventory --base d9903a84…` | Accepted |
| `nix-shell toolchain.nix --run 'python3 ca37f/run.py check'` | The recorded text. Building takes a few minutes, the comparison under two |
| `nix-shell toolchain.nix --run 'python3 ca37f/run.py measure 7 raw.csv'` | `times.txt` |
| `mypy --strict ca37f/run.py` | No issues |

Eleven planted faults, each in a copy, are refused by Agda.
