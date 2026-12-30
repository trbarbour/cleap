# Report: step CA34H (an exact number if of any four blocks two are apart)

29 December 2026 · Claude for Timothy Barbour · Brief: CA34H in `doc/TASK-AGDA-CA34.md` (PR 1439) · Builds on [CA33D](REPORT-CA33D.md) · Trace [`doc/trace/CA34H.md`](../trace/CA34H.md) · Base `792233c37b65f754441c27bf58c994f6867b4e09` · Sources [`agda/clients/CA34H/`](../../agda/clients/CA34H), [`agda/test/refused/CA34H/`](../../agda/test/refused/CA34H), [`agda/ca34h/`](../../agda/ca34h)

## 1. Answer

**The caller needs no classes any more.** CA33D gives the exact number of a union from pairs and triples if the caller sorts the blocks into three classes. The new test asks for nothing. It looks for four blocks of which no two are known to be apart. If there are none, no tuple is in four blocks, and the number is

all singles + all triples − all pairs

**It is stronger, and never weaker.** Wherever CA33D's test gives a number, this one gives the same. This is proved. And it gives numbers for families that have no three classes, like a wheel.

| | CA33D, with classes | This test |
| --- | --- | --- |
| **A wheel: 39 blocks in a ring, and a hub** | No classes exist | **16,777,872** after 117 solves |
| 14 + 13 + 13 planes | 4,078 | 4,078 |
| **The same planes, one in a wrong class** | No number | **4,078** |

**Looking costs little next to the solves.** For the planes the test reads 60,827 cells, and CA33D's 39,169. That takes 23 ms and not 12. With all 2,899 solves it is 156 and 143 ms, and those ranges overlap. For blocks in a path it reads fewer cells than CA33D's test.

## 2. How it works

1. Two blocks are neighbours if the ledger doesn't say that they are apart. They are apart if their high number is 0: by position, or after a solve.
2. From each block the test goes to its earlier neighbours, from there to those that are neighbours of both, and once more. So it finds all groups of two, three and four neighbours in one walk.
3. A group of four stops it. The groups of two and three are just the pairs and triples whose numbers are needed. All others are 0.

| Verdict | Meaning |
| --- | --- |
| `number-is u` | The union has u tuples |
| `crowded f fs` | No two of these four are known to be apart |
| `lacking q qs` | The ledger has no exact answer to these questions yet |

The evidence for each group of four is a zero in the ledger. It isn't stored, since the walk just doesn't go on to a block that is apart. Without a number the limits stay as they were (`closed-by`).

## 3. What is proved

| Statement | Name |
| --- | --- |
| **If the verdict on a sound ledger is a number, the union has that number** | `verdict-right` |
| No four neighbours, so no tuple is in four members | `nothing-in-four` |
| The questions that are read have the whole sums | `pairs-total`, `triples-total` |
| **If four are named, no two of them are apart by the ledger** | `crowded-right` |
| Without such four, and with an answer to each question that is read, the verdict is a number | `enough` |
| **A number from CA33D's test for any classes, so a number from this one,** for the same ledger | `covers` |
| For blocks it is the same number | `same-number` |
| Limits that were safe are safe after the verdict, also for CA32R's client after any parts | `closed-inside`, `union-closed` |

The first six hold for any members that each show finitely many things, not only for blocks.

## 4. Controls

All hold by `refl`.

| Case | Result | Name |
| --- | --- | --- |
| **A wheel of five blocks and a hub** | 62, after 10 pairs and 5 triples | `the-number`, `how-many-needed` |
| CA33D's test for it, with each of the 729 choices of classes | Refused each time | `no-classes` |
| Its ring alone, and CA33D's six planes | 60 and 58 | `others-too` |
| **Four blocks that share something,** all answered | The four are named. The formula would say 16, and 15 is right | `named`, `one-too-many` |
| **CA31D's families** with 7 and 8 tuples | The four are named for both | `no-evidence` |
| Four blocks, and one pair apart | 16 | `with-one-zero` |
| The wheel with nothing solved | All 15 questions are named, and the limits stay | `nothing-solved` |

In the wheel the blocks aren't sets of edges, since a block shows a power of 2. For each two blocks that aren't neighbours there is a bit instead, 0 in one and 1 in the other. Any graph can be made like this.

**Refused:** 16 for the four that share something (`FourTogether`), 8 for CA31D's second family, where it would be right (`NotApart`), and 62 with one answer less (`OneMissing`). Each has a passing neighbour. Thirteen faults planted in `Cliques.agda` were each refused by a proof or a control.

## 5. Compared with exhaustive counts

[`run.py`](../../agda/ca34h/run.py) lists the rows of 8,197 families of CA33D's and of 2,001 made from graphs with four to seven blocks. For each it looks through all choices of three classes.

| | CA33D's families | From graphs |
| --- | --- | --- |
| Families | 8,197 | 2,001 |
| Three classes fit, and both tests have the number | 5,650 | 993 |
| **No classes fit, and this test has the number** | 0 | 7 |
| Four neighbours, no number | 2,547 | 1,001 |
| Of these, no tuple is in four blocks | 1,133 | 0 |

- **The verdict without a solve was predicted exactly,** with the four that are named and the numbers of pairs and triples. Each number was right.
- **Few small families need the new test.** Below seven blocks the wheel of six is the only graph without four neighbours and without three classes. The main gain is that nobody has to find the classes.
- **The test isn't complete.** For 1,133 families the formula would be right, but no pair shows it.
- After CA32R's client, with a quarter, a half or all of its solves, this test never had less than CA33D's. In 65 and 79 families it had a number where the client's own limits didn't meet.

## 6. Counted and measured

"Cells" are looked up in the ledger, counted by GHC. Median of seven rounds in ms for the whole process. The first two number columns are for one look at what is known by position.

| Blocks | Test | Cells, one look | ms, one look | Verdict with what is lacking | Solves | ms, all |
| --- | --- | --- | --- | --- | --- | --- |
| **Wheel of 39 and a hub** | With classes | 361 | 9.8 | 19 pairs in one class | 0 | 9.8 |
| | **Without** | 2,303 | 9.9 | **16,777,872** | 117 | 34 |
| **14 + 13 + 13 planes** | With classes | 39,169 | 12 | 4,078 | 2,899 | 143 |
| | **Without** | 60,827 | 23 | 4,078 | 2,899 | 156 |
| **One plane in a wrong class** | With classes | 248 | 4.8 | 13 pairs in one class | 0 | 5.2 |
| | **Without** | 60,827 | 24 | **4,078** | 2,899 | 166 |
| 20 rows and 20 columns | With classes | 1,180 | 6.1 | 2,160 | 400 | 15 |
| | Without | 5,380 | 6.8 | 2,160 | 400 | 18 |
| 40 blocks in a path | With classes | 1,180 | 16 | 656 | 39 | 32 |
| | Without | 858 | 19 | 656 | 39 | 36 |
| 40 blocks with two images | With classes | 380 | 6.6 | 380 pairs in one class | 0 | 5.2 |
| | Without | 12,750 | 10.4 | 9,690 groups of four | 0 | 15.0 |

- **Where both tests give the number, the ranges for all overlap.** For one look at the planes they don't: 21 to 39 ms, and 11 to 17 with classes.
- **A test of any four blocks would look at 91,390 groups** for 40 blocks. The walk only goes where all are neighbours.
- **CA32R's client knows the wheel too:** its limits meet at the number after 115 solves, in 42 ms. For the planes they don't meet.
- **Losing:** if many blocks share one image, all groups of four are counted here, 9,690. A client that only wants the verdict stops at the first.

Times come from GHC's runtime, after a warm-up, interleaved, with a new process each time. Starting and stopping take 0.89 ms. Live data are at most 2.07 MB, measured in a further run with GHC's option `-G1` and frequent collections. Limits of 60 s and 2 GB weren't reached. Every number was checked against one worked out by hand. Ranges are in [`times.txt`](../../agda/ca34h/times.txt), counts in [`recorded.txt`](../../agda/ca34h/recorded.txt), samples in [`raw.csv`](../../agda/ca34h/raw.csv).

## 7. Limits

- **Four neighbours stop it,** though perhaps no tuple is in all four. Then a solve for the four would be needed, or CA32R's limits.
- **It names every group of four** if one reads the whole list. For 40 blocks that all share something these are 91,390. The first one costs little.
- **It goes through all pairs each time.** To use it after each solve one needs a way to go on from where it stopped. That is CA34S.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca34h/run.py record'`, and `measure 7 agda/ca34h/raw.csv` | As in sections 5 and 6. By hand, not in CI |
| `mypy --strict agda/ca34h/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca34h/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 792233c3…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Use this test in place of CA33D's** where the classes aren't known, or may be wrong. It never knows less.
2. **With classes that are known to be right CA33D's test reads fewer cells,** if there are few classes and many blocks.
3. **CA34S should install it step by step** in CA33R's certificate.
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
