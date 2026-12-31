# Report: step CA36E (the triple sum corrected by the fours)

30 December 2026 · Claude for Timothy Barbour · Brief: CA36E in `doc/TASK-AGDA-CA36.md` (PR 1571) · Builds on [CA35D](REPORT-CA35D.md), [CA35R](REPORT-CA35R.md) and, for the comparison, [CA35S](REPORT-CA35S.md) · Trace [`doc/trace/CA36E.md`](../trace/CA36E.md) · Base `001d878051e87f7514eb0b44309bd2989dde4260` · Sources [`agda/clients/CA36E/`](../../agda/clients/CA36E), [`agda/test/refused/CA36E/`](../../agda/test/refused/CA36E), [`agda/ca36e/`](../../agda/ca36e)

## 1. Answer

**The number of a union is now known although four blocks share a tuple, as long as no five do.** CA35D's test stops at four blocks of which each three share something. This one also reads how many tuples the four share.

**On three bits it settles most of what CA35S left open.** Representatives stand for all families that differ only by the order of bits or blocks, or by opposite bits:

| | Representatives | Families |
| --- | --- | --- |
| Families of five blocks | 66,372 | 2,869,685 |
| Still open after CA35S's client with all its probes | 453 | 19,548 |
| Of these, with a number here | 421 | 18,324 |
| Still open after both | 32 | 1,224 |

In the last 1,224 five blocks do share a tuple. Then the equation is wrong, and the test names the five.

**This counts what can be known, and says nothing about time.** The numbers above need every candidate for four solved.

## 2. The equation

S₁ to S₄ are the sums over all single blocks, pairs, triples and fours.

| Holds | If | Name |
| --- | --- | --- |
| S₁ + S₃ ≤ union + S₂ + S₄ | Always | `never-below` |
| **union + S₂ + S₄ = S₁ + S₃** | No tuple is in five blocks | `exact₅` |
| No tuple is in five blocks | The equation holds | `thin₅-if-exact` |

They are proved for any finite images, not only for blocks. The first line gives a lower limit without any certificate.

## 3. The test

A *candidate* is four blocks of which each three may share something. All other fours count as zero.

| Reply | When |
| --- | --- |
| `number-is` | All needed answers are there, and of each five blocks some four share nothing |
| `five-share` | Five blocks are found of which each four share something |
| `lacking` | A pair or a triple has no exact answer yet |
| `lacking₄` | Only candidates for four have none |

Beside the reply there is always a lower limit. In place of a missing four it takes the smallest of the four triples, which is never too low a count for the four. Without all pairs and triples it is 0.

The test solves nothing. Answers for fours are given to it in a list, because a ledger holds pairs and triples only.

## 4. What is proved

| Statement | Name |
| --- | --- |
| **A number is the number of the union** | `verdict-right`, `union-right` |
| **The lower limit is never above it,** also with missing fours and if five are named | `at-least-right`, `union-at-least` |
| With a number, of each five blocks some four share nothing | `each-five`, `never-in-five` |
| Of five that are named, each four really share something | `five-right` |
| Safe limits stay safe | `closed-inside`, `union-inside` |
| If CA35D's test gives a number, this one gives the same | `suffices` |
| **With all candidates solved, the reply is a number or names five** | `complete` |

Blocks are counted by position, so the same block may come more than once.

## 5. Controls

All hold by `refl`, and each number is also counted from the rows.

| Case | Result | Name |
| --- | --- | --- |
| x = 0, x = y, y = z, z = 0 | 7. CA35D's sum gives 8 | `ring` |
| One block four times | 2 | `the-same-four` |
| The ring, and a row whose four share nothing, without an answer for the four | `lacking₄`, at least 7. The row has 8 | `lacking-one` |
| An answer for the four in another order | Not found | `another-order` |
| **One singleton five times** | The five are named, at least 0. The union has 1 | `the-same-five` |
| x = 0 twice, y = 0, z = 0, x = 1 | 8, one candidate | `repeated` |
| Five candidates, of which one shares nothing | 8 | `only-one` |
| None, one and two blocks | 0, 1, 1 | `few` |

**Refused:** the number 1 for five equal singletons (`FivePoints`), and a number while the four has no answer (`NoFour`). Each has a passing neighbour.

**Twelve faults were planted in the code that computes.** Agda refused eleven of them in the proofs. The twelfth forgot some of the lacking triples and was seen by no check, so `pairs-only` was added, which refuses it.

## 6. Compared with an account from the rows

[`run.py`](../../agda/ca36e/run.py) makes the 49 nonempty images from the rows, and all 2,869,685 families of five with repetition. This part uses nothing of an earlier step. It gives the review's histogram:

| Candidates for four | Families | Of these, no four share a tuple |
| --- | --- | --- |
| 0 | 2,076,084 | 2,076,084 |
| 1 | 635,712 | 240 |
| 2 | 64,856 | 0 |
| 3 | 2,376 | 0 |
| 4 | 0 | 0 |
| 5 | 90,657 | 0 |

The equation holds for all 2,779,028 families with fewer than five candidates, and the lower limit for all families.

**The compiled program was asked about 77,569 families,** each with all candidates solved, with only some of them, and with CA35D's test. These are the 66,372 representatives, CA35D's 8,197 others with hidden names, and 3,000 random families of six or seven blocks, with up to 35 candidates. Every reply was what the account from the rows says: the number, the five, or what is lacking, and the lower limit.

**Beside CA35S's client,** with all credit and all probes, by families:

| CA35S's client | Candidates | Families | With a number here |
| --- | --- | --- | --- |
| Known without probes | 0 to 3 | 2,756,480 | 2,756,480 |
| Known without probes | 5 | 89,337 | 24 |
| Known with probes | 0 | 4,320 | 4,320 |
| Still open | 1 | 16,068 | 16,068 |
| Still open | 2 | 1,872 | 1,872 |
| Still open | 3 | 288 | 288 |
| Still open | 5 | 1,320 | 96 |

So neither replaces the other. The client knows 89,313 families from its own limits that this test can't count, because five blocks share a tuple. [`recorded.txt`](../../agda/ca36e/recorded.txt) also has the representatives.

## 7. Limits

- Nothing was timed. Whether solving the fours pays is CA36R's question.
- An answer for four is found only under the same order of members that the test uses.
- Three bits are few. The share of open families that are settled may differ on larger ones.
- `run.py` is run by hand. CI checks the modules and the two refused files.

## 8. Commands

| Command, in `agda/` | Result |
| --- | --- |
| `bash caf2/run.sh roots $(cat ca36e/roots.txt)` | Accepted |
| `python3 -B caf3/gate.py inventory --base 001d8780…` | Accepted |
| `nix-shell toolchain.nix --run 'python3 ca36e/run.py check'` | The recorded text, in about three and a half minutes |
| `mypy --strict ca36e/run.py` | No issues |
