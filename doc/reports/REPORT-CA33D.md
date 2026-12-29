# Report: step CA33D (an exact number from pairs and triples, for three classes of blocks)

29 December 2026 · Claude for Timothy Barbour · Brief: CA33D in `doc/TASK-AGDA-CA33.md` (PR 1378) · Builds on [CA32R](REPORT-CA32R.md), [CA32P](REPORT-CA32P.md) and [CA29D](REPORT-CA29D.md) · Trace [`doc/trace/CA33D.md`](../trace/CA33D.md) · Base `5a3df3da925f27308e7ec899c02aec2e32423e3e` · Sources [`agda/clients/CA33D/`](../../agda/clients/CA33D), [`agda/test/refused/CA33D/`](../../agda/test/refused/CA33D), [`agda/ca33d/`](../../agda/ca33d)

## 1. Answer

**The gap on the cube closes, without one more solve.** For 14 + 13 + 13 planes CA32R's client ends at 4,006 to 4,078 after 2,899 solves. The same ledger gives exactly 4,078:

10,240 single tuples + 2,366 in triples − 8,528 in pairs = 4,078 = 4,096 − 2 · 3 · 3

**The ledger holds all that is needed, and nothing else was paid for:** 533 pairs and 2,366 triples. After 780 solves the test says that 2,119 triples are lacking, and the old limits stay.

**The reason is a theorem for any family of members.** Union and pairs together are never more than singles and triples together. They are equal just when no tuple is in four members. Three classes whose members are apart make sure of that.

**The test also shows a much shorter way.** It names what it lacks. Solving that list at once, without computing limits on the way, takes 132 ms and not 823.

## 2. How it works

1. The caller gives each block one of three classes. This is a claim, and nothing is believed.
2. **Each two blocks of one class must be apart by the ledger:** their high number is 0. A zero proved by position counts, and so does a solved pair that is empty.
3. Only pairs and triples from different classes are read. An answer that follows from others counts too, so an empty pair makes its triples 0.
4. The verdict is one of three.

| Verdict | Meaning |
| --- | --- |
| `number-is u` | The union has u tuples |
| `together p ps` | These pairs of one class aren't known to be apart |
| `lacking q qs` | The ledger has no exact answer to these questions yet |

Without a number the limits stay as they were (`closed-by`). The test solves nothing.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **Union + pairs ≤ singles + triples,** for any members | `Fourth.never-above` |
| **They are equal just when, of any four members that show a tuple, two are the same** | `Fourth.exact` |
| Classes whose members are apart are enough for that | `apart-three` |
| The questions that are read have the whole sums | `pairs-total`, `triples-total` |
| **If the verdict on a sound ledger is a number, the union has that number.** The classes are no premise | `verdict-right` |
| Limits that were safe are safe after the verdict | `closed-inside` |
| **With the classes accepted and an answer to each question that is read, the verdict is a number** | `enough` |
| The ledger of CA32R's client is sound after any parts, so all this holds for it | `sound-after`, `union-is`, `union-closed` |

**Not proved:** that a number stays a number after more solves. It did for all families of section 5.

## 4. Controls

All hold by `refl`.

| Case | Result | Name |
| --- | --- | --- |
| **3 + 2 + 1 planes of 4 by 4 by 4 points** | 58, after 11 pairs and 6 triples | `the-number`, `how-many-needed` |
| One triple missing | That triple is named | `last-triple` |
| Nothing solved | All 17 questions are named, and the limits stay | `nothing-solved`, `still-safe` |
| **A plane in a wrong class** | The two planes that it crosses are named | `crossing` |
| **One tuple in four blocks,** two of them in one class | The two are named | `in-one-class` |
| The same without the check | 16, and the union has 15 | `one-too-many` |
| **CA31D's families with 7 and 8 tuples** | The sum is 8 for both, and all 81 choices of classes are refused | `only-one-right`, `no-classes` |

The last line shows that the test isn't complete. For the family with 8 tuples the sum is right, but it has no such classes. No test that reads only a ledger could accept it, since the other family has the same ledger.

**Refused:** 15 for the sum over four blocks that share a tuple (`FourInOne`), a number with one triple missing (`MissingTriple`), and a number for wrong classes (`WrongClasses`). Each has a passing neighbour. Eighteen faults planted in `Classes.agda` and `Fourth.agda` were each refused by a proof or a control.

## 5. Compared with exhaustive counts

[`run.py`](../../agda/ca33d/run.py) lists the rows of 8,197 families of up to six blocks. Each is asked with random classes, and 4,161 of them also with classes that fit. The verdict without a solve is predicted exactly, with the two pairs named and the numbers of pairs and triples. Then what is lacking is solved, and separately CA32R's client runs with a verdict after each solve.

| | Classes that fit | Random classes |
| --- | --- | --- |
| Families | 4,161 | 8,197 |
| A number without a solve | 963 | 1,478 |
| **A number with just the answers that were lacking** | 3,198 | 1,506 |
| Refused | 0 | 5,213 |
| After CA32R's client a number, and its own limits don't meet | 16 | 2 |
| **CA32R's limits meet, and the verdict isn't a number** | 1,405 | 4,854 |

- Each number was right, and none was lost again by more solves.
- **Neither test replaces the other.** CA32R's client often stops before all that this test needs is solved, because its limits have met.
- 286 random choices are refused although no two blocks of a class share anything. The test by position doesn't see this, and a solve for the pair would.

## 6. Counted and measured

"Cells" are looked up in the ledger, counted by GHC. Median of seven rounds in ms for the whole process.

| Blocks | Way | Limits | Verdict | Solves | Cells | ms |
| --- | --- | --- | --- | --- | --- | --- |
| **14 + 13 + 13 planes,** 780 allowed | CA32R | 4,006 to 4,390 | | 780 | 296,998 | 156 |
| | With the verdict | 4,006 to 4,390 | Lacks 2,119 triples | 780 | 335,972 | 175 |
| All allowed | CA32R | 4,006 to 4,078 | | 2,899 | 1,434,069 | 923 |
| | **With the verdict** | 4,006 to 4,078 | **4,078** | 2,899 | 1,497,977 | 823 |
| | **What is lacking, at once** | | **4,078** | 2,899 | 97,799 | 132 |
| **The same, one plane in a wrong class** | With the verdict | 4,006 to 4,078 | 13 pairs in one class | 2,899 | 1,434,317 | 998 |
| | What is lacking, at once | | 13 pairs in one class | 0 | 496 | 5.5 |
| 20 rows and 20 columns | CA32R | 2,160 | | 400 | 123,309 | 77 |
| | What is lacking, at once | | 2,160 | 400 | 2,760 | 15 |
| 40 blocks in a path | CA32R | 656 | | 39 | 14,891 | 40 |
| | What is lacking, at once | | 656 | 39 | 2,760 | 33 |
| 40 blocks with two images | CA32R | 512 | | 58 | 16,945 | 16 |
| | With the verdict | 512 | 380 pairs in one class | 58 | 17,325 | 15 |

- **The verdict itself costs little:** for the planes 4% more cells and 0.3% more memory allocated. The times of CA32R with and without it can't be told apart, since their ranges overlap widely, 685 to 1,339 ms and 735 to 1,061.
- **Most of the time goes to the limits on the way.** The same 2,899 solves without them take about a sixth of the time. But then there is nothing to show before the end.
- **Losing:** a refused choice costs a few cells, and gives nothing.

Times come from GHC's runtime, after a warm-up, interleaved, with a new process each time. Starting and stopping take 0.80 ms. Live data are at most 2.07 MB, measured in a further run with frequent collections. Limits of 60 s and 2 GB weren't reached. Every number was checked against one worked out by hand. Ranges are in [`times.txt`](../../agda/ca33d/times.txt), counts in [`recorded.txt`](../../agda/ca33d/recorded.txt), samples in [`raw.csv`](../../agda/ca33d/raw.csv).

## 7. Limits

- **The caller finds the classes.** Nothing here looks for them. For the planes they are the three directions.
- **Three classes at most.** With four, a tuple can be in four blocks, and the fourfold numbers would be needed.
- **No answer before all is solved.** For limits on the way CA32R's client is still needed.
- That there are no extra solves is counted for the families of section 6, and not proved.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca33d/run.py record'`, and `measure 7 agda/ca33d/raw.csv` | As in sections 5 and 6. By hand, not in CI |
| `mypy --strict agda/ca33d/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca33d/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 5a3df3da…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **CA33R should stop on this verdict,** next to CA32R's limits and not in place of them. Each knows numbers that the other doesn't.
2. **If only the exact number is wanted and the classes are known,** solve what the verdict lacks, at once.
3. **Read the verdict seldom:** it goes through the whole list each time.
4. **Change nothing shared.**

No decision of Tim's is needed for this step to land.
