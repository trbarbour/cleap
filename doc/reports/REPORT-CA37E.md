# Report: step CA37E (what five named blocks imply), with an erratum for CA36R

31 December 2026 · Claude for Timothy Barbour · Brief: CA37E in `doc/TASK-AGDA-CA37.md` (PR 1637) · Builds on [CA36E](REPORT-CA36E.md) and [CA36R](REPORT-CA36R.md) · Trace [`doc/trace/CA37E.md`](../trace/CA37E.md) · Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1` · Sources [`agda/clients/CA37E/`](../../agda/clients/CA37E), [`agda/test/refused/CA37E/`](../../agda/test/refused/CA37E), [`agda/ca37e/`](../../agda/ca37e)

## 1. Answer

**Five named blocks don't prove that a tuple is in all five.** The name says that each four of them share something. Two chains of five blocks get the same verdict and the same lower limit, 15. One union has 16 tuples and the other 15.

**The sum with fours is wrong exactly when some tuple is in five blocks.** It is too small then, by C(m − 1, 4) for each tuple in m blocks. The sum is singles − pairs + triples − fours.

**CA36R's report said too much, for one family of 906.** In 905 a tuple really is in five blocks. In family 311 none is, and the sum is the number. In four of the 905 the five that are *named* share nothing, but five others do.

**The 1,224 weighted cases of CA36E are all genuine.** CA36E's report was right about them.

**One more solve decides for five blocks.** The sum and the number that all five share add up to the union.

## 2. What is proved

For any number of blocks with any columns, hidden names included.

| Statement | Name |
| --- | --- |
| The sum and the excess C(m − 1, 4), added up over the tuples, are the union | `Blocks.misses` |
| If five blocks share k tuples, the sum and k are at most the union | `Blocks.too-small` |
| So if they share any, the sum isn't the union | `Blocks.never-right` |
| If no five share a tuple, the sum is the union | `Blocks.right-if-none` |
| For exactly five blocks the sum and the number that all share are the union | `Blocks.one-solve` |

The lists of tuples in these theorems are any lists without repetition that hold what the blocks show. `Rows` has the same for all families whose joins and counts are exact.

## 3. The closed cases

**The chains.** On bits x, y, z and w the blocks say x = 0, x = y, y = z, z = w and w = b.

| | b = 0 | b = 1 | Name |
| --- | --- | --- | --- |
| Each single, pair, triple and four | 8, 4, 2, 1 | 8, 4, 2, 1 | `Chain.the-same-counts` |
| CA36E's verdict | The five, at least 15 | The five, at least 15 | `Chain.the-same-verdict` |
| The union | 16 | 15 | `Chain.other-unions` |
| All five share | 1 | 0 | `Chain.five-together` |

**Family 311** of CA36R's held-out families has eight blocks on five bits. CA36E's verdict names five of them, with 32 as lower limit. The union has 32, and the five share nothing (`Family311.named`).

**Refused:** that the named five share a tuple (`NamedIsShared`), and that the sum is the union of the first chain (`SumIsUnion`). Each file has a passing neighbour, which is the same claim for the other chain.

## 4. The families again

[`run.py`](../../agda/ca37e/run.py) builds CA36R's own program, asks it about CA36R's own families, and looks at the replies with the rows that each block shows. A family that isn't settled falls in one of three groups.

| Families | CA36R's step | Number known | Named five share a row | Named five don't, five others do | No row in five |
| --- | --- | --- | --- | --- | --- |
| 3,000 held out | Alone | 1,458 | 1,537 | 4 | **1** |
| 3,000 held out | After the client | 2,094 | 901 | 4 | **1** |
| 19,548 of five blocks on three bits, by weight | Either | 18,324 | 1,224 | 0 | 0 |

- **The formula fails for 1,541 of the 3,000.** The step alone names five in 1,542. The ordinary client finds the number of 636 families for which the formula fails, from its own limits.
- **After the client 906 are left, and the formula fails for 905.** For family 311 the client's limits are 28 to 33. The step raises them to 32 to 33.
- **The five families without a row in the named five** are 311, 1034, 2163, 2267 and 2429. [`recorded.txt`](../../agda/ca37e/recorded.txt) gives a row for each four of the named blocks, and a row in five others where there is one.
- **In 16 families some five mislead,** so each four share a row and all five don't. In 15 of them other fives are genuine.
- The most blocks that a row is in are 4, 5, 6, 7 and 8 in 1,459, 1,042, 413, 79 and 7 families. These are the review's counts.

The theorem of section 2 is also compared with a count of the rows, for all 3,453 families.

## 5. Erratum for CA36R

The old files stay as they are. Read these places so:

| Place | It says | Correct |
| --- | --- | --- |
| [REPORT-CA36R](REPORT-CA36R.md), section 1 | In the other 906, five blocks share too much for this sum | In 905 a row is in five blocks and the sum is too small. In family 311 the sum is the number, but the verdict can't tell |
| REPORT-CA36R, section 1 | Fours are wasted where five blocks share a tuple | Also where each four of five share something and all five don't. The 17,324 fours of the held-out families include those for family 311 |
| REPORT-CA36R, section 7 | Five that share a tuple are only found after all fours are paid | What is found then is five of which each four share something |
| [Trace of CA36R](../trace/CA36R.md), "Five that share end the count" | Then the sum with fours can't give the number (`thin₅-if-exact`) | Then the verdict can't certify the sum. `thin₅-if-exact` speaks of a tuple in five blocks, and the verdict doesn't give one |
| [`ca36r/run.py`](../../agda/ca36r/run.py), `held_out` | Four or five bits, one or two conditions | Three to five bits, one to three conditions |

CA36R's theorems, its program and its counts of what is known are right. `five-right` claims only that each four of the named blocks share something. Its limits are safe in both cases. The summary of PR 1621 has the first error too.

## 6. Limits

- The theorems take a list of the union's tuples. They aren't a cheaper way to count.
- No timing: nothing new is compiled.
- `run.py` is run by hand. CI checks the modules and the two refused files.

**For CA37R:** a solve of the five named blocks is worth its price only if it is positive or there are exactly five blocks. A zero says nothing about other fives.

## 7. Commands

| Command, in `agda/` | Result |
| --- | --- |
| `bash caf2/run.sh roots $(cat ca37e/roots.txt)` | Accepted |
| `python3 -B caf3/gate.py inventory --base d9903a84…` | Accepted |
| `nix-shell toolchain.nix --run 'python3 ca37e/run.py check'` | The recorded text. Building CA36R's program takes minutes, the comparison 42 s |
| `mypy --strict ca37e/run.py` | No issues |

Five planted faults, each in a copy, are refused by Agda: a wrong excess in two ways, a five that repeats a block, a chain that forgets b, and another five for family 311.
