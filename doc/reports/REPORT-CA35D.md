# Report: step CA35D (an exact number if of any four blocks three share nothing)

30 December 2026 · Claude for Timothy Barbour · Brief: CA35D in `doc/TASK-AGDA-CA35.md` (PR 1507) · Builds on [CA34H](REPORT-CA34H.md) and [CA33D](REPORT-CA33D.md) · Trace [`doc/trace/CA35D.md`](../trace/CA35D.md) · Base `7e6261fac493e606c37f0c6597398a549b8a5fa4` · Sources [`agda/clients/CA35D/`](../../agda/clients/CA35D), [`agda/test/refused/CA35D/`](../../agda/test/refused/CA35D), [`agda/ca35d/`](../../agda/ca35d)

## 1. Answer

**The review's stronger test is right, and it is proved.** CA34H gives the exact number of a union if of any four blocks two share nothing. It is enough that three of them share nothing. The number is as before

all singles + all triples − all pairs

**It never knows less than CA34H, and it asks for nothing extra.** The triples that serve as evidence are needed for the sum anyway.

All 2,869,685 families of five blocks on three bits:

| | Families | CA34H | This test | CA33F's client |
| --- | --- | --- | --- | --- |
| Of any four, two share nothing | 1,965,780 | All | All | All but 36,972 |
| **Not so, but of any four, three share nothing** | **110,304** | None | **All** | All but 11,988 |
| Neither, but no four share a tuple | 240 | None | None | 24 |
| Some four share a tuple | 793,361 | None | None | 774,029 |

**So there are 110,304 more certificates, but only 11,988 more numbers.** In the other 98,316 families the ordinary client's limits meet by themselves. The first two columns agree with the review's table.

## 2. How it works

CA34H goes from each block to its earlier neighbours, that is those that the ledger doesn't call apart. So it finds all groups of two, three and four neighbours. This step changes only what is done with four.

| Verdict | Meaning |
| --- | --- |
| `number-is u` | The union has u tuples |
| `uncovered f fs` | The ledger knows of these four that each three share something |
| `lacking q qs` | The ledger has no exact answer to these questions yet |

- **A triple without an answer is no evidence,** neither for nor against. Then the verdict is `lacking`.
- **An answer may be stored or inferred,** and the members of a stored triple may be in any order.
- If three of the four aren't known to share something, the walk doesn't look for a fourth one.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **If the verdict on a sound ledger is a number, the union has that number** | `verdict-right` |
| Then of any four members three share nothing, | `number-covers` |
| and so no tuple is in four of them | `covered-thin` |
| **If CA34H's verdict is a number, this one is the same number,** for any ledger | `suffices` |
| **If four are named, each three of them really share something** | `uncovered-right` |
| So no other sound ledger gives a number either. More solves can't help | `no-number-ever` |
| If of any four members three share nothing, the verdict is a number once the questions have answers | `enough` |
| Limits that were safe are safe after the verdict, also for CA32R's client after any parts | `closed-inside`, `union-closed` |

They hold for any members that each show finitely many things. Only the last line has a version for blocks alone.

**With all answers the test therefore decides exactly the condition,** and says which four break it.

## 4. Controls

All hold by `refl`.

| Case | Result | Name |
| --- | --- | --- |
| **x = 0, y = 0, x ≠ y, and all tuples** | 4. CA34H names the four | `counted` |
| The same triples, solved in another order of their members | 4 | `any-order` |
| Only the pairs are solved | The one empty triple is lacking. The three with the full block are inferred | `unknown-is-no-evidence` |
| Then this triple | 4 | `one-solve-more` |
| **The same block four times** | The four are named. The formula says 4, and 2 is right | `the-same` |
| **x = 0, x = y, y = z, z = 1** | The four are named, though nothing is in all of them and the formula is right | `not-shown` |
| The same with three of the four triples | The fourth one is lacking | `named-late` |
| CA34H's wheel | 62, as before | `as-before` |

**Refused:** the number for x = 0, x = y, y = z, z = 1 (`InARow`), for the first case with only the pairs (`Unknown`), and for four equal blocks (`SameFour`). Each has a passing neighbour. Twelve faults planted in `Triples.agda` were each refused by a proof.

## 5. Compared with exhaustive counts

[`run.py`](../../agda/ca35d/run.py) lists the rows of each block. For five blocks on three bits it takes one family for all that differ only by the order of the bits, by opposite bits or by the order of the blocks. These are 66,372. It weights each with how many there are. 8,197 other families have up to six blocks.

**Each verdict was predicted:** the number, or the four that are named and how many more there are.

| Other families | Families | CA34H | This test | The client's limits don't meet |
| --- | --- | --- | --- | --- |
| Of any four, two share nothing | 6,577 | 6,577 | 6,577 | 67 |
| **Not so, but of any four, three share nothing** | 194 | 0 | **194** | 37 |
| Neither, but no four share a tuple | 12 | 0 | 0 | 12 |
| Some four share a tuple | 1,414 | 0 | 0 | 321 |

**After the client.** Its limits don't meet in 68,508 of the families of five blocks. In 44,640 of them its ledger is enough for this test. In 4,320 more it is after further solves, 4,464 in all. CA34H can help in 36,972.

**With fewer solves the test helps less.** The client got only a part of all solves here, for five blocks:

| Part | The limits meet | Not so, but this test has a number |
| --- | --- | --- |
| All | 2,801,177 | 44,640 |
| Half | 2,508,941 | 15,216 |
| A quarter | 754,587 | 0 |

**For the 110,304 families the client pays 1,110,936 solves, and all pairs and triples would be 1,698,288.** So this test shouldn't replace the client's limits. It should wait until they stop.

The client's part depends on the order of the blocks. One order was taken for each family.

## 6. Counted and measured

"Cells" are looked up in the ledger, counted by GHC. Median of seven rounds in ms for the whole process. For the two tests all questions that this step asks for are solved first, so both see the same ledger.

| Blocks | Test | Answer | Solves | Cells | ms |
| --- | --- | --- | --- | --- | --- |
| 14 + 13 + 13 planes | CA34H | 4,078 | 2,899 | 163,592 | 199 |
|  | **This test** | 4,078 | 2,899 | 220,376 | 169 |
|  | CA33F's client | 4,006 to 4,078 | 2,899 | 1,382,817 | 959 |
| **The planes beside a triangle and a block that crosses it** | CA34H | 1 group of four | – | 105,690 | – |
|  | **This test** | 6,222 | 2,909 | 221,139 | 216 |
|  | CA33F's client | 6,150 to 6,222 | 2,909 | 1,379,281 | 1,079 |
| 13 triangles and a block that crosses them | CA34H | 13 groups of four | – | 4,901 | – |
|  | **This test** | 1,648 | 130 | 8,567 | 17 |
|  | CA33F's client | 1,648 | 104 | 45,058 | 31 |
| 24 blocks, each two share something and no three | CA34H | 10,626 groups of four | – | 80,546 | – |
|  | **This test** | 6,261,372 | 2,300 | 167,900 | 1,036 |
|  | CA33F's client | 6,261,372 | 2,300 | 525,740 | 1,032 |
| A wheel of 39 blocks and a hub | CA34H | 16,777,872 | 117 | 5,619 | 37 |
|  | **This test** | 16,777,872 | 117 | 6,555 | 36 |
|  | CA33F's client | 16,777,872 | 115 | 45,113 | 46 |
| 40 blocks with two images | CA34H | 9,690 groups of four | – | 89,530 | – |
|  | **This test** | 9,690 groups of four | 2,660 | 810,580 | 410 |
|  | CA33F's client | 512 | 58 | 16,945 | 17 |

Where CA34H names four, it doesn't read the triples. So Agda never works out their answers, and its time says nothing.

- **The planes beside a triangle need this test.** CA34H has no number, and the client stops at 6,150 to 6,222.
- **Where CA34H has the number too, the times of the two tests overlap,** though this one reads more cells.
- **For the triangles alone, and for blocks of which no three share anything, the client has the number too.** In the first case it pays fewer solves.
- **Losing:** for 40 blocks with two images all 2,660 solves are paid before the four are named, and the client is done after 58. Four solved triples would be enough to know it.

Times come from GHC's runtime, after a warm-up, interleaved, with a new process each time. Starting and stopping take 0.93 ms. Live data are at most 1.07 MB, measured in a further run with GHC's option `-G1` and frequent collections. Limits of 60 s and 2 GB weren't reached. Each number was checked against one worked out by hand. Ranges are in [`times.txt`](../../agda/ca35d/times.txt), counts in [`recorded.txt`](../../agda/ca35d/recorded.txt), samples in [`raw.csv`](../../agda/ca35d/raw.csv).

## 7. Limits

- **It isn't complete.** For x = 0, x = y, y = z, z = 1 the formula is right, but pairs and triples can't show it. CA31D has two families with the same pairs and triples and different numbers.
- **It asks for all that is lacking at once.** Which question to pay first is left to CA35S.
- **It starts from the beginning each time,** as CA34H does.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca35d/run.py record'`, and `measure 7 agda/ca35d/raw.csv` | As in sections 5 and 6. By hand, not in CI |
| `mypy --strict agda/ca35d/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca35d/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 7e6261fa…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Use this test in place of CA34H's** where a ledger is looked at in the end. It never knows less, and both ask for the same questions where CA34H has a number.
2. **Keep the client's limits first.** They mostly meet with fewer solves.
3. **In CA35S name four as soon as their triples are known,** and pay for missing ones only from a budget of their own.
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
