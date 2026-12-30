# Report: step CA35F (the fourth intersection from a solved triple)

30 December 2026 · Claude for Timothy Barbour · Brief: CA35F in `doc/TASK-AGDA-CA35.md` (PR 1507) · Builds on [CA33E](REPORT-CA33E.md), CA27F and CA24K · Trace [`doc/trace/CA35F.md`](../trace/CA35F.md) · Base `7e6261fac493e606c37f0c6597398a549b8a5fa4` · Sources [`agda/clients/CA35F/`](../../agda/clients/CA35F), [`agda/test/refused/CA35F/`](../../agda/test/refused/CA35F), [`agda/ca35f/`](../../agda/ca35f)

## 1. Answer

**A solved triple can be reused, for every block of the language.** The number that a fourth block shares with it is exactly the number of a fresh join of all four. No fragment had to be left out: equal, turned, fixed and repeated positions and hidden names are all carried.

**For one union of four blocks it is seldom worth it.** The last question gets up to nine times cheaper, but it is one of fifteen solves, and most families don't ask it. To keep four solved triples at hand costs memory. In all, it was 17% faster with many hidden names, and 16% slower with many shown ones.

**For one triple with many other blocks it is worth it from the first on.** Sixteen further blocks took 193 ms and not 521 ms.

**The number of free bits is a poor guide to which triple to use.** The conditions of the block that was left out are solved again, and they can cost more than the triple's bits.

## 2. What is kept

After a triple is solved, each of its positions shows a fixed bit, or a free bit, or a free bit turned round. That is all that is kept. The names of the three blocks and their conditions are gone, and so are free names that no position shows.

| The triple | What is kept |
| --- | --- |
| Three positions. The first two differ, the third is 1 | One free bit x: x, not x, 1 |
| One name in all three positions | One free bit x: x, x, x |
| The first two are equal and differ | Nothing. It is empty, and the fourth block isn't looked at |

**The fourth block is then restricted.** Its new positions are the free bits. Each of its old positions gets one condition: it is this bit, or equal to that free bit, or different from it. Its own conditions stay. The result is again a CA27F block, so it is counted as always.

**The number of the triple comes from the same solve,** as a power of two of its free bits. So the four triples of CA33E's interval are kept at no extra solve. The forms are only worked out if the last question is asked, since the compiled program is lazy.

## 3. What is proved

| Statement | Name |
| --- | --- |
| What is kept shows just the block's tuples, and each by one row of the free bits | `solve-right` |
| The number read from it is the block's | `number-right` |
| The restricted block shows a row just when the fourth block shows the tuple of that row | `restricted-shows` |
| **The restricted count is the count of the fresh join** | `count-right`, `fourth-right` |
| **The union's number, and whether the last question was asked, are the same as with a fresh join,** whichever triple is used | `reusing-right` |
| That number is the size of the union | `union-right` |

The blocks may have any number of names, positions and conditions. Nothing needs fuel. "Triple" in the first four rows can be any block, so also a pair or four.

## 4. Closed cases

All hold by `refl`.

| Case | Shared by all four | Name |
| --- | --- | --- |
| Two positions that differ in the triple. The fourth block says they are equal | 0 | `conflicting` |
| The same, and it says they differ | 4 | `conflicting` |
| The triple has 1 at a position, the fourth block 0 | 0 | `other-bit` |
| The fourth block speaks of a hidden name of its own | 4, 2 | `by-hidden` |
| The fourth block has one name in all positions | 0, 2, 1 | `repeated-positions` |
| An empty triple | 0 | `empty-triple` |

For the union: CA33E's planes give 8 without the last question, and CA31D's two sums give 7 and 8 with it, for each choice of the triple (`planes`, `even`, `odd`).

**Refused:** a turned bit read as the same bit (`TurnedIsNotEqual`), a hidden name counted (`HiddenAreDropped`), a triple used with one of its own blocks (`OtherBlock`), and a last question left out where the interval has two numbers (`StillAsked`). Each has a passing neighbour. Eighteen faults planted in `Solved.agda` and `Fourth.agda` were each refused, sixteen by a proof and two by a closed case.

## 5. Compared with an independent account

[`run.py`](../../agda/ca35f/run.py) works out every tuple from the rows of the blocks and solves nothing.

- **8,000 families of four blocks.** All six ways give the number of the union, and ask the last question just when the limits from the rows differ. That is so in only 63 families, and 6,868 have an empty triple.
- **7,994 triples with one to five other blocks.** So the restriction itself is tested 23,968 times, also where the interval would have made it needless.

## 6. Counted and measured

Six ways to get the number of four blocks were compared. All solve the four single blocks, six pairs and four triples first, and that preparation is in every number.

| Request | Way | Asked | Steps in the store | ms for 20: median (range) | Allocated MB | Live MB |
| --- | --- | --- | --- | --- | --- | --- |
| planes, 60 more bits | CA33E's way out | no | 46,488 | 134.01 (129.37-144.18) | 759.20 | 0.48 |
|  | Interval, fresh join | no | 46,488 | 134.58 (128.28-151.85) | 758.55 | 0.47 |
|  | Triple with the fewest free bits | no | 46,488 | 156.61 (151.02-213.24) | 758.75 | 1.45 |
|  | With the most | no | 46,488 | 162.80 (151.46-170.37) | 758.75 | 1.45 |
|  | Least work left | no | 46,488 | 158.28 (151.31-193.29) | 758.75 | 1.45 |
| odd sums, 60 more bits | CA33E's way out | yes | 65,202 | 152.81 (151.80-154.22) | 877.92 | 0.47 |
|  | Interval, fresh join | yes | 65,202 | 150.40 (147.72-155.75) | 877.32 | 0.47 |
|  | Triple with the fewest free bits | yes | 48,561 | 174.76 (164.99-208.59) | 783.80 | 1.45 |
|  | With the most | yes | 48,561 | 173.73 (164.08-176.96) | 783.80 | 1.45 |
|  | Least work left | yes | 48,561 | 174.55 (169.34-178.83) | 783.81 | 1.45 |
| odd sums, chains of 40 hidden names | CA33E's way out | yes | 576,012 | 590.17 (578.23-621.52) | 3484.33 | 1.14 |
|  | Interval, fresh join | yes | 576,012 | 601.00 (575.49-612.95) | 3483.77 | 1.13 |
|  | Triple with the fewest free bits | yes | 467,472 | 508.95 (470.08-540.36) | 2821.86 | 1.38 |
|  | With the most | yes | 467,472 | 507.84 (481.62-516.30) | 2822.06 | 1.38 |
|  | Least work left | yes | 467,472 | 503.47 (487.96-513.23) | 2822.09 | 1.38 |
| odd sums, chains in the last block only | CA33E's way out | yes | 62,148 | 71.14 (68.57-77.87) | 378.65 | 0.34 |
|  | Interval, fresh join | yes | 62,148 | 70.74 (68.40-74.34) | 378.10 | 0.34 |
|  | Triple with the fewest free bits | yes | 61,014 | 74.69 (69.93-76.57) | 370.36 | 0.42 |
|  | With the most | yes | 53,643 | 67.96 (64.12-72.04) | 332.03 | 0.42 |
|  | Least work left | yes | 53,643 | 68.39 (62.84-76.77) | 332.07 | 0.42 |
| odd sums, the last block fixes 60 bits | CA33E's way out | yes | 113,292 | 142.67 (140.06-157.69) | 813.87 | 0.51 |
|  | Interval, fresh join | yes | 113,292 | 139.99 (135.25-143.26) | 813.27 | 0.51 |
|  | Triple with the fewest free bits | yes | 96,591 | 155.89 (148.67-163.06) | 746.57 | 1.06 |
|  | With the most | yes | 96,651 | 145.80 (143.67-162.18) | 719.61 | 1.06 |
|  | Least work left | yes | 96,591 | 155.29 (149.49-197.32) | 746.59 | 1.06 |
| an empty triple, 60 more bits | CA33E's way out | no | 21,065 | 71.58 (71.06-79.55) | 399.01 | 0.40 |
|  | Interval, fresh join | no | 45,833 | 122.80 (115.21-125.35) | 706.96 | 0.47 |
|  | Triple with the fewest free bits | no | 45,833 | 140.60 (134.28-179.54) | 707.11 | 1.19 |
|  | With the most | no | 45,833 | 139.06 (131.80-160.60) | 707.11 | 1.19 |
|  | Least work left | no | 45,833 | 139.94 (132.40-191.35) | 707.11 | 1.19 |

The first triple does as the one with the fewest free bits, except where the last block fixes 60 bits: there it is the one with the most.

- **The last question itself becomes cheap.** For the odd sums with 60 more bits it takes 2,073 steps and not 18,714.
- **With many hidden names the whole gets faster,** 503 and not 601 ms.
- **With many shown names it gets slower,** 175 and not 150 ms, although it allocates 11% less. Four solved triples stay alive until the last question, and live memory goes from 0.5 to 1.5 MB. That the collector copies them is the likely reason, not one that was isolated.
- **If the interval has one number, all of this is loss:** 158 and not 135 ms for the planes.
- **The largest or smallest triple can be the wrong one.** With the long chains in the last block only, all triples have the same free bits. The rule by free bits solves the long block again. The rule for the least work leaves out a short one. Where the last block fixes 60 bits, the triple with the fewest free bits is the slowest way, and the estimate chooses it too.
- **CA33E's way out needs 11 solves and not 14** if a triple is empty, and about half the time.

**One triple and many other blocks:**

| Request | Way | Others | Steps in the store | ms for 20: median (range) | Allocated MB | Live MB |
| --- | --- | --- | --- | --- | --- | --- |
| one triple and 1 more, 60 more bits | Each a fresh join | 1 | 18,721 | 41.15 (38.92-42.86) | 209.82 | 0.44 |
|  | The three solved once | 1 | 10,465 | 35.49 (34.63-43.66) | 185.11 | 0.40 |
| one triple and 4 more, 60 more bits | Each a fresh join | 4 | 74,890 | 146.51 (137.88-151.19) | 697.34 | 0.82 |
|  | The three solved once | 4 | 16,711 | 69.30 (65.22-102.16) | 343.09 | 0.56 |
| one triple and 16 more, 60 more bits | Each a fresh join | 16 | 299,656 | 520.97 (470.89-554.39) | 2648.85 | 1.27 |
|  | The three solved once | 16 | 41,785 | 192.79 (187.22-198.05) | 976.41 | 1.00 |

**Here reuse wins from the first question on,** with the solve of the triple counted: 35 and not 41 ms for one, 193 and not 521 ms for sixteen. Nothing else is kept alive.

Seven rounds after a warm-up, interleaved, on a quiet machine, for the whole process and the same request 20 times. Starting and stopping takes 0.8 ms. Live memory is the largest seen in one more run with frequent collections. No run was stopped. The first series was thrown away, because other checks ran beside it; its medians say the same in all the points above. Raw samples: [`raw.csv`](../../agda/ca35f/raw.csv), all lines: [`times.txt`](../../agda/ca35f/times.txt), counts: [`recorded.txt`](../../agda/ca35f/recorded.txt). These are single programs on one machine, and not formal bounds.

## 7. Limits

- **Only the last question gets cheaper.** Four single blocks, six pairs and four triples are still solved afresh.
- **It is needed seldom.** In most families the interval has one number.
- **CA33E's way out stops early at an empty triple.** The ways here always solve all four triples, so they do more there.
- **A solved triple isn't kept across requests.** The ledger of the resumable client holds numbers and not blocks.
- **The rule for the least work** is an estimate from the numbers of names, free bits and conditions. It isn't the best in all cases, as section 6 shows.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the six modules and the four refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca35f/run.py record'`, and `measure 7 agda/ca35f/raw.csv` | As in sections 5 and 6. By hand, not in CI |
| `mypy --strict agda/ca35f/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca35f/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 7e6261fa…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Leave CA33E's way out as it is** for a single union of four blocks.
2. **Use a solved triple where one group meets many further blocks,** as when a client asks for all groups of four that hold the same three. Solve it once, count the others, and let it go.
3. **If a later step wants it inside the way out,** it should keep one triple and not four, and only once the interval is known to be open.
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
