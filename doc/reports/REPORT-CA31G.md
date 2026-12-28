# Report: step CA31G (the forest inequalities for weighed tuples)

28 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA31.md` (PR 1259), CA31G · Trace [`doc/trace/CA31G.md`](../trace/CA31G.md) · Base `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7` · Sources [`agda/clients/CA31G/`](../../agda/clients/CA31G), [`agda/test/refused/CA31G/`](../../agda/test/refused/CA31G), [`agda/ca31g/`](../../agda/ca31g)

## 1. Answer

**CA30D's inequalities hold for masses too,** if each visible tuple has one weight, a natural number, in all blocks that show it. The mass of a block is then the sum over its different tuples. Blocks and triples weigh at most as much as the union and all pairs, and the upper limit from a forest holds as well. This is proved for all blocks, forests and weights. With the weight 1 it is CA30D's statement.

**When the limits are exact, only tuples that weigh something count.** A tuple of weight 0 may be spread over blocks that aren't linked.

**Weights of the blocks' own are combined only after a check.** The check gives one weight for each tuple, or two blocks and a tuple to which they give two weights. In the second case there are no limits.

**Hidden names are how it goes wrong.** Two blocks show the same tuples and all their weights are 1. One of them has one more free name, which isn't seen, so its tuples weigh 2. Without the check the "limits" say 4 or 2, by the order of the two blocks.

**Don't compute limits this way to save time.** For tuple counts, limits from pairs avoid all lists. For masses, each block and each pair is listed to add up its weights, and then listing the union once is much faster: 0.27 s against 21 s for 20 blocks of 256 tuples. The inequalities are a theorem to use where masses of blocks and pairs are known in another way.

## 2. How it works

| Module | Content |
| --- | --- |
| `Exact` | Masses, for any members that show finitely many things: the inequalities and when they are equalities |
| `Combine` | Members with weights of their own: one weight for all, or a clash |
| `OfBlocks` | The same for CA27F's blocks; the weight 1; weights by CA30G's signed names |
| `Controls` | Closed cases |
| `Program` | What the compiled comparison prints. Not in the verified core |

**No inequality is proved again.** A tuple of weight m is taken as m things: the tuple with each number below m. CA29D's and CA30D's theorems are about any members that show finitely many things, so they are used as they are. A tuple of weight 0 is no thing at all, which is why it doesn't matter for equality.

**The check looks at pairs of blocks,** and only at the tuples that both show. What a block says about other tuples is never asked.

## 3. What is proved

For all numbers of blocks, forests, plans of triples, and weights.

| Statement | Name |
| --- | --- |
| **Blocks and triples weigh at most as much as the union and all pairs** | `triple-masses` |
| The union and the edges of a forest weigh at most as much as the blocks, and these at most as much as the union and all pairs | `forest-masses` |
| The computed limits: from pairs ≤ with triples ≤ the union ≤ from the forest | `limits` |
| **Equality with triples, just when each tuple of positive weight is linked** | `triple-equal` |
| The upper limit is the mass, just when each tuple of positive weight is connected | `upper-equal` |
| Without triples: just when no tuple of positive weight is in three blocks | `Exact.lower-when` |
| With the weight 1 each sum is CA30D's, and so is the inequality | `unit-sums`, `unit-triples` |
| **With a clash there is no common weight,** and no limits are given | `no-common`, `no-limits` |
| With any common weight there are limits, and they are right for it | `answered`, `limits-right` |
| **Other signed names, with the pairs turned along, leave each tuple's weight and each mass** | `relabelled`, `relabelled-mass` |
| So a relabelled block fits just where it did | `relabelled-fits` |

`limits-right` and `limits` are about any list that has each tuple of the union once.

## 4. Controls

| Case | What happens | Name |
| --- | --- | --- |
| Tuples 00, 01, 10, 11 weigh 1, 2, 4, 8; four blocks in turn | 14 below, 14, 20 above | `by-hand` |
| All weights 1 | CA30D's numbers, 3, 3, 5 and 0, 1, 2 | `all-one` |
| A tuple whose blocks aren't linked, with weight 5, and with weight 0 | 0, 5, 10; and 0, 0, 0 | `unconnected` |
| **One class named in four ways:** by a name, by its opposite, by the opposite of its opposite, and by a block's only name | Limits 3 and 3 | `relabelling` |
| One of them without turning its pair | Refused: 1 against 2 for the tuple 0 | `not-turned` |
| **One hidden name more** | Refused: 1 against 2 | `hidden-completions` |
| What the sums would say | 4, or 2 in the other order | `by-order` |
| The hidden name's weights are 1 and 0, or both blocks weigh 2 | Limits | `hidden-neighbours` |
| Other weights for tuples that aren't shared | Limits | `nothing-shared` |

| Wrong account | Refused file |
| --- | --- |
| Limits in spite of the hidden name | `HiddenCompletions` |
| The mass taken for the number of tuples | `ByCount` |
| Equality for an unlinked tuple that weighs something | `AnyWeight` |
| The opposite name with its pair as it was | `NotTurned` |

I also planted ten faults in copies, and Agda refuses all of them: a copy too many, all copies the same, equality without a look at the weight, a pair of blocks with the second one's weights, only the last block compared, tuples of one block instead of shared ones, an older weight taken, limits in spite of a clash, a pair that isn't turned, and a mass that is the number of tuples.

## 5. Compiled

[`agda/ca31g/run.py`](../../agda/ca31g/run.py) compares the program with an account in Python that lists all rows of each block.

- **2,500 families of up to six blocks with a table of weights agree** in all four sums, both limits and the mass of the union. 714 have the weight 1 only, and there the limits are CA30D's. In 397 a tuple of the union weighs nothing. In 26 the sums are equal although such a tuple isn't linked.
- **3,500 families whose blocks have weights of their own agree** on whether there is a common weight, on the limits if so, and else on a clash that is real:

| How they were made | Limits | Refused |
| --- | ---: | ---: |
| To fit, with other names, signs, hidden names and orders | 1,000 | 0 |
| The same with one pair turned by mistake | 648 | 352 |
| The same with one more hidden name, whose weights are 1 and 0, 0 and 1, or 1 and 1 | 764 | 236 |
| Weights at random | 147 | 353 |

A mistake isn't always seen: the block may have two equal weights, or share no tuple with the others. Then the limits are right all the same, for the weights as given.

**Work and times** for one request in a new process: median (least to most) of seven rounds after a warm-up, the order mixed. A process without a request takes 3.87 ms (3.43 to 7.65).

| Blocks of 8 positions | Limits of the mass, ms | Mass of the listed union, ms | Limits of the count, ms | Conditions told to the store: limits, union |
| --- | ---: | ---: | ---: | ---: |
| 3 with the same 256 tuples | 317 (307 to 319) | **42 (40 to 43)** | 4.4 (4.2 to 4.9) | 298,640, 46,044 |
| 10 | 4,845 (4,781 to 4,970) | **134 (129 to 202)** | 9.8 (8.1 to 13.9) | 3,748,632, 153,480 |
| 20 | 21,043 (20,733 to 21,246) | **268 (254 to 278)** | 20.9 (20.4 to 22.6) | 15,456,112, 306,960 |
| 20, two images of 128 tuples in turn | 8,709 (8,635 to 9,054) | **210 (202 to 221)** | 18.8 (17.8 to 20.3) | 7,411,206, 327,400 |

With weights of their own, 20 blocks of 256 tuples take 9,230 ms (9,106 to 9,696), the check of all pairs included.

**Why:** a number of tuples is a power of two, and comes from the classes of names without a list. A mass has no such form for a free table of weights. The count of the pairs grows with the square of the blocks, and each pair is listed.

Four processors, a load of 0.93 before the start. While the timing ran I only edited files on that machine. All cases are in `times.txt`, all rounds in `raw.csv`.

## 6. Limits

- Weights are natural numbers. The proof uses this, since a thing can't be there half a time. Fractions with a common denominator can be scaled first.
- The mass of a block is a sum over its list of tuples, so the number of positions has to be small. If the weights are products over positions, a block's mass has a product form (CA29F). Whether pairs have one as well is open, and it would be the way to fast limits.
- `combine` doesn't repair weights. If there is a clash the caller has to decide what the hidden names mean.
- A common weight is one for the tuples that some block shows. The one that `combine` finds is 0 elsewhere.

## 7. Checks

| Command | Result |
| --- | --- |
| `CLEAP_AGDA_BASE=c0e7d49f9158c8249a417565d5e62a1fa2ca18a7 agda/scripts/check.sh` | Passed, all 12 parts, on 28 December, in one tree with the other two steps of this thread, which share no file with this one |
| `agda/caf2/run.sh roots $(cat agda/ca31g/roots.txt)` | Passed. The four modules reach only the core's builtins |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca31g/run.py check'`, and `time` | As in section 5. By hand, not in CI |
| `scripts/check-trace.sh` | Passed |

Toolchain: the one that `agda/toolchain.nix` pins. All verified modules have `--safe --cubical-compatible` and fatal warnings, with no postulate or hole. Left to CI: the same check on GitHub's machine.

**Proved:** section 3 for all cases. **Tested:** the closed cases of section 4 inside Agda, and the finite comparison of section 5. **Observed in compiled code:** the steps. **Measured:** times. **Trusted for section 5 only:** the reader of requests, Agda's compiler, GHC and the Python account.
