# Report: step CA34R (no test on numbers narrows the interval for four blocks)

29 December 2026 · Claude for Timothy Barbour · Brief: CA34R in `doc/TASK-AGDA-CA34.md` (PR 1439) · Builds on [CA33E](REPORT-CA33E.md), [CA34E](REPORT-CA34E.md) and [CA34F](REPORT-CA34F.md) · Trace [`doc/trace/CA34R.md`](../trace/CA34R.md) · Base `d6949955981e449561bedf41a63a8f6e466423f3` · Sources [`agda/clients/CA34R/`](../../agda/clients/CA34R), [`agda/test/refused/CA34R/`](../../agda/test/refused/CA34R), [`agda/ca34r/`](../../agda/ca34r)

## 1. Answer

**The tests of CA34E and CA34F save no question for all four blocks, and this is now a theorem.** For any four blocks one of two things holds (`ends`):

- CA33E's interval is one number, and all four share just that many, or
- it goes from 0 to the smallest of the four triples, which isn't empty, and **both ends pass every test**.

So if one number is left after all tests, the interval was that number before (`same-question`). A client with these tests asks for all four in the same cases as CA33E's client.

| | Families | Asked for all four: interval alone | With both tests | Saved | An end removed | A number inside removed |
| --- | --- | --- | --- | --- | --- | --- |
| **CA33E's families of blocks** | 8,000 | 66 | 66 | **0** | 0 | 11 |
| All closed sets of three bits | 316,251 | 112 | 112 | **0** | 0 | 0 |
| Closed sets of four to six bits, a sample | 60,000 | 8,453 | 8,453 | **0** | 0 | 2,318 |

**The overhead is all cost and no gain:** four checks for an empty triple, twelve inequalities for 0, and six products for each other number. It wasn't timed, since the theorem rules out any gain. The coordinator asked for the proof in place of a timing.

## 2. Why

Take four closed sets, a pair P of them, and the two triples U and V inside P.

1. **If U lacks an element of P, it has at most half of P.** Let y be the missing one, and x in U. Then u ⊕ x ⊕ y is in P and not in U, and different u give different ones.
2. **So if U and V together are more than P, one of them is all of P.** Then the other one is what all four share. The lower limit reaches this number, and the smallest triple is no more than it. The interval is one number.
3. **Otherwise the lower limit is 0.** The upper one is the smallest triple (CA34E). If that is 0, all is known.
4. **If it isn't, the test for 0 is passed.** It asks whether a set A has as many elements alone as a triple of A has outside the fourth set.
   - If all four share nothing, that is CA34E's theorem.
   - If they share some o, there is a w in A and E that is in neither B nor C. By step 1 neither triple in the pair of A and E is the whole pair, so there are y outside B and z outside C. One of y, z and o ⊕ y ⊕ z will do. Then x ⊕ o ⊕ w is in A alone for each x in A, B and C but not E.
5. **The smallest triple passes the six products,** as CA34F proved for every triple.

No size has to be a power of 2.

## 3. What is proved

| Statement | Name |
| --- | --- |
| At least half of a closed set is outside a closed set that lacks one of its elements | `Room.half` |
| Two triples that are more than their pair: one is the pair, the other is all four | `Room.whole-pair` |
| **Room for a triple even if all four share something,** unless a triple is a whole pair | `Room.room` |
| One number, or from 0 to the smallest triple with the twelve inequalities true | `Ends.known-or-open` |
| The test for 0 never rules out a 0 that is right | `Ends.zero-right` |
| **For blocks: the right number passes all tests** | `Right.sound` |
| **For blocks: one number, or both ends stay** | `Right.ends` |
| One number is left only if the interval was one | `Right.same-question` |
| If CA33E's client goes on, two different numbers are left | `Right.still-asked` |

`Room` and `Ends` hold for any four finite sets that are closed under an operation from which each of its three arguments can be found again. `blocks-closed` gives CA34F the hypothesis that it left open, from CA34E.

**The theorem is about these tests.** But any other law for the number of tuples that *one* block shows can't help either. The smallest triple is such a number itself, and it passes. A law would have to join several of the numbers. This remark is not a theorem here.

## 4. Closed cases

All hold by `refl`.

| Case | Result | Name |
| --- | --- | --- |
| **CA31D's even and odd sums:** the same ten numbers, and all four share 0 and 1 | 0 and 1 are both left, for each | `parity` |
| The same with two more bits, interval 0 to 4 | 1 goes. 0, 2, 3 and 4 stay | `inside` |
| One tuple in three equal blocks of two | The test rules out 0. But the interval had only 1 | `already-out` |
| **Sets that aren't closed,** interval 0 to 1 | The test takes 0 out. For one of two families with these numbers 0 was right | `wrongly-out` |
| One more tuple for three of them | 0 stays | `one-more` |

**Refused:** 0 dropped for the even sums (`ZeroDropped`), the test for 0 with sets that aren't closed (`AnySets`), and `same-question` where two numbers are left (`NotOne`). Each has a passing neighbour. Twelve faults planted in `Zero.agda`, `Room.agda`, `Ends.agda` and `Right.agda` were each refused.

## 5. Compared with enumeration

[`run.py`](../../agda/ca34r/run.py) counts all numbers from the sets, with its own test for 0 and CA34F's Python account of the rest. Its output is in [`recorded.txt`](../../agda/ca34r/recorded.txt).

- **The 66 families are those of CA33E's report.** In 10 of them all four share nothing, in 16 the smallest triple, and in the other 40 something between.
- **The right number was never ruled out** for closed sets.
- **The test for 0 does rule out 0** in 508 of the 8,000 families. The interval had excluded 0 in each.
- **Closed is needed.** Of 32,768 families of any sets, the tests rule out the right number for 8,624.

## 6. Limits

- **Four blocks.** Nothing is said of five.
- **Numbers between the ends** can be removed. That shortens no interval, and the limits of the union come from the ends.
- That both ends really occur for blocks with the same ten numbers is shown for `parity` only. CA34D has sets for every number of the interval, but they needn't be blocks.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the three refused files | Accepted, and refused with the messages they state |
| `python3 agda/ca34r/run.py check` | As in sections 1 and 5, in 7 s. By hand, not in CI |
| `mypy --strict agda/ca34r/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca34r/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base d6949955…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for the table in section 1 and for section 5 only:** the Python account. No module declares a primitive or binds a builtin. The proofs have no assumptions beyond their stated premises.

## 8. Recommendation

1. **Put none of these tests into a client.** CA33E's interval already says all that they can say about its ends.
2. **Stop looking for tests on the ten numbers of four blocks,** as long as they are laws for single sizes or for one pair. To save the fourth question, something else than numbers has to be read, such as the conditions of the blocks.
3. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
