# Report: step CA33E (when four blocks need the question for all four)

29 December 2026 · Claude for Timothy Barbour · Brief: CA33E in `doc/TASK-AGDA-CA33.md` (PR 1378) · Builds on [CA32P](REPORT-CA32P.md) · Trace [`doc/trace/CA33E.md`](../trace/CA33E.md) · Base `5a3df3da925f27308e7ec899c02aec2e32423e3e` · Sources [`agda/clients/CA33E/`](../../agda/clients/CA33E), [`agda/test/refused/CA33E/`](../../agda/test/refused/CA33E), [`agda/ca33e/`](../../agda/ca33e)

## 1. Answer

**The four blocks', pairs' and triples' numbers alone often tell how much all four share, and then the last question isn't needed.** They give a lowest and a highest number q for it. If the two are the same, the union is known.

| Of 8,000 families of four blocks, the question for all four is asked for | CA32P | The interval |
| --- | --- | --- |
| If all ten solves go to the way out | 486 | **66** |
| After CA31R's client has had ten solves | 104 | **66** |

**These 66 can't be saved by any test that reads the ten numbers only.** The interval is as tight as it can be for finite sets: each number in it is that of four sets with the same ten numbers and the same single ones. This is proved.

**It replaces both of CA32P's tests, and it is useful without an allowance for the last question.** Then the limits are those of the interval, and 7,934 of the 8,000 unions are known.

**The saving is one question in fifteen.** For wide blocks that is a fifth of the memory allocated. The times are too close to tell apart.

## 2. How it works

For each set of the four members, some tuples show just these members. None of the fifteen numbers can be negative. With q for all four:

| Tuples in just | How many | So q is |
| --- | --- | --- |
| Three members | Triple − q | At most the triple |
| Two members | Pair − its two triples + q | At least its two triples − the pair |
| One member | Single + its three triples − its three pairs − q | At most what is left of it |

- **The term for a pair is often below zero without q.** Then it says nothing about q. The program subtracts the pair from the triples, and a cut at 0 is the right answer.
- **For a member the additions come first.** With the subtraction first, a cut at 0 would give 3 where 0 is right (`cut-off`).
- Union = singles + triples − pairs − q, so the limits for q give those for the union.

A ledger without an exact answer to one of the ten questions gives no limits. It names what is lacking (`needs`). The way out completes these from the ordinary allowance, as CA32P's does.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **The number of all four is in the interval,** for any four members | `four-between`, `four-inside` |
| **The union is between the limits that follow** | `union-inside` |
| One number in the interval is the number | `forced` |
| What is read off a sound ledger is right | `read-right` |
| **The interval is tight:** if some four sets have the given numbers, q is in it just when some four sets have these numbers and share q. A set of tuples for each of the fifteen kinds is given by its size | `just-between`, `attained` |
| The union is between the limits after any allowances | `attempt-good`, `union-around` |
| Ten solves and one question are always enough | `ten-enough`, `union-known` |
| With ten solves and one number in the interval the question is given back | `ten-enough` |
| An empty triple is such a case | `empty-forced` |

**Not proved:** that the interval is one number whenever CA31R's limits meet on a complete ledger. It follows by hand from tightness, since those limits read the same ten numbers. It held for all 8,000 families: the new way out never asked where CA32P's didn't.

## 4. Controls

All hold by `refl`.

| Case | The interval | The union | Name |
| --- | --- | --- | --- |
| **Four planes of 4 points.** CA32P asks for all four | 1 | 8 | `saved` |
| **Four sets with one tuple in each three of them.** No triple is empty | 0 | 4 | `forced-none` |
| **CA31D's families** with 7 and 8 tuples, both | 0 to 1 | 7 to 8 | `ambiguous` |
| The same with the question | | 7, and 8 | `asked-for` |
| Nine of ten answers | The tenth is named | | `one-missing` |
| Even sums with two more names | 0 to 4 | | `wide` |

**Refused:** 0 as the upper limit for the family with 7 tuples (`ParityForced`), sets that share 5 where the interval ends at 4 (`TooMany`), and a limit from nine answers (`NineAnswers`). Each has a passing neighbour. Sixteen faults planted in `Interval.agda`, `Client.agda` and `Tight.agda` were each refused by a proof.

## 5. Sets and blocks differ

**A forced 0 with four triples that aren't empty exists for sets, and not for blocks.** A block's tuples are those of a system of equations between bits, so they form a flat: a point, a line, a plane and so on. For a forced 0 one member must be covered by its three pairs, with nothing in all four. Three flats inside a flat that pairwise meet but have no common point cover at most three quarters of it. This is an argument by hand.

**Not each number in the interval is that of four blocks.** Even sums with two more names have the interval 0 to 4. A block shows no tuple or a power of 2, so 3 is only for sets. So the interval isn't always the best for blocks. A client that knows this could drop such numbers.

[`run.py`](../../agda/ca33e/run.py) counted both:

| | Families | No empty triple: different sets of ten numbers | One number in the interval | It is 0 |
| --- | --- | --- | --- | --- |
| **Sets,** none or one tuple of each of the 15 kinds, all of them | 32,768 | | 32,385 | |
| Of these with no empty triple | 17,408 | | 17,025 | 960 |
| **Blocks of 3 names,** all shown, all families | 211,876 | 115 | 114 | 0 |
| **Blocks of 4 names,** all shown, all families | 177,556,160 | 1,307 | 1,291 | 0 |
| Blocks of 5 names, a sample | 500,000 | 2,946 | 2,909 | 0 |

For 3 and 4 names every number in each of the 17 wider intervals was found with blocks.

## 6. Compared with exhaustive counts

- **Sets:** the compiled interval was compared with a formula with signs, written anew, for all 32,768. For each number in each interval there were sets that share it.
- **Blocks:** 8,000 families of four, with 45 settings of the allowances. The number was always between the limits. The new way out never had wider limits than CA32P's, and never used more solves or questions when one was allowed.
- **Reading a ledger** after 0 to 10 of the answers: limits are told for 57 families at the start, for 5,516 after the six pairs and for all after ten. They were always those of the formula.

| Of 8,000 families, the number is known | CA32P | The interval |
| --- | --- | --- |
| Ten solves for CA31R's client, no question for all four | 7,706 | **7,934** |
| Ten solves for CA31R's client, one question | 8,000 | 8,000 |
| No client, ten solves for the way out, no question | 57 | **7,934** |

Without an allowance for the last question CA32P's way out does nothing, by its design. No solve for a pair or a triple was saved.

## 7. Counted and measured

"Cells" are looked up in the ledger, and "meet" counts steps along names. Both are counted by GHC. Median of seven rounds in ms for the whole process. In all rows CA31R's client comes first with ten solves.

| Blocks | Way | Limits | Questions | Cells | Meet | Allocated MB | ms |
| --- | --- | --- | --- | --- | --- | --- | --- |
| **Four planes and 60 more bits** | CA32P | 2⁶³ | 1 | 551 | 65,269 | 47.5 | 14.1 |
| | The interval | 2⁶³ | 0 | 508 | 46,488 | 38.1 | 12.2 |
| **Odd sums and 60 more bits** | CA32P | 2⁶³ | 1 | 551 | 65,202 | 44.1 | 14.9 |
| | The interval | 2⁶³ | 1 | 508 | 65,202 | 44.1 | 12.9 |
| | No question allowed | 7 · 2⁶⁰ to 2⁶³ | 0 | 508 | 46,421 | 38.1 | 13.3 |
| Four planes, 3 bits | CA32P | 8 | 1 | 551 | 379 | 0.43 | 1.49 |
| | The interval | 8 | 0 | 508 | 288 | 0.39 | 1.23 |

**The ranges of the times overlap in every pair of rows,** such as 11.4 to 17.4 ms and 9.4 to 18.0. So the times show no gain. The counts do: a question less, and for wide blocks 20% less memory allocated.

Times come from GHC's runtime, after a warm-up, interleaved, with a new process each time. Starting and stopping take 0.95 ms. Live data are at most 0.47 MB, measured in a further run with frequent collections. Limits of 60 s and 2 GB weren't reached. Every number was checked against one worked out by hand. Ranges are in [`times.txt`](../../agda/ca33e/times.txt), counts in [`recorded.txt`](../../agda/ca33e/recorded.txt), samples in [`raw.csv`](../../agda/ca33e/raw.csv).

## 8. Limits

- **Four blocks only.** For five there are 31 kinds of tuples, and the unknowns are the fourfold numbers and the fivefold one.
- **Tightness is proved with sizes.** The step from fifteen sizes to four sets of that many tuples isn't formalised.
- **It helps only where the last question would be asked at all.** In 7,514 of the 8,000 families CA32P's tests save it already.

## 9. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the six modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca33e/run.py record'`, and `measure 7 agda/ca33e/raw.csv` | As in sections 5 to 7. By hand, not in CI |
| `mypy --strict agda/ca33e/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca33e/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 5a3df3da…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 to 7 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 10. Recommendation

1. **Use this way out instead of CA32P's for four blocks.** It is simpler, asks less and never knows less.
2. **Use the interval also without an allowance for the last question.** It costs nothing once the ten numbers are there.
3. **Don't look for a better test of the ten numbers.** For sets there is none. For blocks one could use that each number is 0 or a power of 2.
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
