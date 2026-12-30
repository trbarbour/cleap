# Report: step CA35N (an index of the places instead of a scan)

30 December 2026 · Claude for Timothy Barbour · Brief: CA35N in `doc/TASK-AGDA-CA35.md` (PR 1507) · Builds on [CA34T](REPORT-CA34T.md) and CA11C's trie · Trace [`doc/trace/CA35N.md`](../trace/CA35N.md) · Base `7e6261fac493e606c37f0c6597398a549b8a5fa4` · Sources [`agda/clients/CA35N/`](../../agda/clients/CA35N), [`agda/test/refused/CA35N/`](../../agda/test/refused/CA35N), [`agda/ca35n/`](../../agda/ca35n)

## 1. Answer

**The quadratic scan is gone, and the text is the same.** Each selected place is looked up once in an index, and not compared with all others. For every input the new writer gives exactly CA34T's text: the same places in the order of their first times, the same references and the same misses. This is proved. The format, its version and its reader are CA34T's.

**It is faster from about 1,000 different places on.** 128 blocks, median ms for the whole process:

| Numbers | Write the text: scan | Index | References alone: scan | Index |
| --- | ---: | ---: | ---: | ---: |
| 256, all different | 131 | 128 | 76 | 72 |
| 1,024, all different | 303 | 197 | 147 | 78 |
| 2,048, all different | 618 | 335 | 399 | 117 |

For 256 the ranges overlap, and for 1,024 texts they just do. The others are apart.

**With many repeats it gains and loses nothing in time.** For 1,024 numbers from 256, 16 or 1 different ones all ranges overlap. There it allocates up to a third more, because a key is read to its end each time that its place comes again.

## 2. How it works

| Module | Content |
| --- | --- |
| `Indexed` | The key, the pass, `write-indexed` |
| `Right` | The theorems |
| `Controls` | Closed cases |
| `Program` | What the compiled comparison does. Not in the verified core |

- **The key** of a place is a list of bits: the bits of its row, then its choices, then the names of the choices. In front of each bit stands `true`, and behind each word `false`. So one word can't run into the next one.
- **The order in the key is that in which CA34T compares.** Places of one plan mostly differ in the bits of the row, so the trie decides early, and as the key is lazy the rest is never made.
- **The pass** holds how many places were met, and a trie from CA11C with the number of each at its key. A miss changes nothing. A key that is found gives a reference to the earlier place. Otherwise the place is written, gets the next number and goes into the trie.

## 3. What is proved

For every plan code, fuel, first decisions, keys, rule and list of numbers:

| Statement | Name |
| --- | --- |
| **The text is CA34T's**, symbol for symbol | `same-text` |
| So whatever is read from it is the same | `read-the-same` |
| Two places have one key just when they are equal, and the comparison of the keys gives what `same-place` gives | `key-only`, `key-tells` |

For any type of places, with a key that tells them apart:

| Statement | Name |
| --- | --- |
| The pass gives the places and references of CA34T's scan: order of first times, repeats, misses | `pass-right`, `as-scanned` |
| It does so for places that the caller supplies, also ones that no search found | `as-before` |

**Bounds on the model:**

| Statement | Name |
| --- | --- |
| A lookup takes at most one step more than the key has bits, however many places there are | `lookup-bound` |
| A word of n bits adds 2n + 1 bits to its key | `spell-length` |
| The trie has at most two nodes for each different place, and no more bits than all their keys | `index-small` |

So for a fixed plan the lookups grow with the numbers and not with their square. These are statements about Agda's functions. What GHC makes of them is counted in section 6.

## 4. Controls

| Case | What happens | Name |
| --- | --- | --- |
| A key by hand | Row, signs, names, each word with its end | `by-its-words` |
| Names `0`, `11` and `01`, `1` with equal signs | Different keys. Without the ends of words they would be equal | `told-apart` |
| Keys of which each begins the next one, one of them empty | Kept apart, numbered by first times in both orders | `first-times`, `other-way` |
| Only misses, or nothing | No place | `nothing-met` |
| CA34T's example with two numbers for one place | CA34T's text, which is written by hand there | `as-by-hand`, `two-ranks` |

| Wrong account | Refused file |
| --- | --- |
| Names one behind the other are enough | `NamesCanBeCut` |
| A repeat moves its place back | `LastTimeIsNoFirstTime` |
| A miss takes a number | `MissTakesNoNumber` |

Each has a right neighbour next to it. 14 faults planted in `Indexed.agda` were each refused, such as a word without its end, a key without the signs, a trie that isn't extended or a miss that takes a number.

## 5. Compared

[`agda/ca35n/run.py`](../../agda/ca35n/run.py) uses CA34T's own Python writer for the text and counts the length of the keys itself. **12,000 requests agree** with 90,232 numbers. For each, the text by the index, the text by the scan, the number of places with all references, and the length of all keys are compared, and three answers per number are read from the new text.

| Requests | |
| --- | ---: |
| With a repeat | 5,005 |
| With two numbers for one place | 1,335 |
| With a miss in front of a row | 3,127 |
| With a new place behind a repeat | 1,469 |
| Without any place | 5,984 |

## 6. Counted and measured

**Counts for 1,024 numbers**, references and text together:

| | All different | From 256 | From 16 | From 1 |
| --- | ---: | ---: | ---: | ---: |
| Places compared, scan | 1,049,600 | 344,152 | 25,855 | 3,071 |
| Places compared, index | 0 | 0 | 0 | 0 |
| Steps of `sameID`, scan | 3,593,448 | 2,508,728 | 1,888,113 | 1,801,431 |
| Steps of `sameID`, index | 941,290 | 935,170 | 839,401 | 808,636 |
| Steps along keys in tries, scan | 85,134 | 80,319 | 15,594 | 1,262 |
| Steps along keys in tries, index | 123,150 | 827,455 | 985,600 | 985,388 |
| Steps that make keys, index | 11,627 | 496,640 | 496,640 | 496,640 |

- **Making keys:** a step makes two bits. All keys together have 984,064 bits here, 961 each. With all numbers different only 2.3% of the steps are made, because the first bits already tell the places apart. A repeat needs its whole key.
- **Most steps of `sameID` belong to the search and to selecting the rows.** About 854,000 remain when no reference is made at all.
- **2,048 different numbers:** the scan makes 4,196,352 comparisons, four times those for 1,024. The index takes 82,260 steps along keys of its own instead of 38,016, and 24,576 to make keys.
- **Making all keys to their ends** takes 100 ms for 1,024 numbers, with the search and the reading of the request. The same search with one number takes 52 ms.

**Allocation and live data.** Live is the largest amount in one run with frequent full collections.

| Numbers | Allocated MB, scan | Index | Live MB, scan | Index |
| --- | ---: | ---: | ---: | ---: |
| 1,024, all different | 763 | 671 | 4.79 | 4.72 |
| 2,048, all different | 1,615 | 1,211 | 5.55 | 5.02 |
| 1,024 from 256 | 334 | 342 | 4.78 | **7.87** |
| 1,024 from 16 | 178 | 213 | 4.81 | 4.73 |
| 1,024 from 1 | 160 | 198 | 4.82 | 4.76 |
| 1,024 different ones, 16 for each of 64 places | 230 | 259 | 4.86 | 4.75 |

Mostly the plan is what is live. With 256 places that come again the index holds 3 MB more. The keys in the trie are then needed to their ends, which are 246,016 bits for 256 places.

**How it was measured.** Seven rounds after a warm-up, the order mixed, a new process each time. Starting and stopping take 5.8 ms. Four processors, with nothing else running that I started. Every output was compared. The limits of 120 s and 3 GB weren't reached. Ranges are in [`times.txt`](../../agda/ca35n/times.txt), counts in [`recorded.txt`](../../agda/ca35n/recorded.txt), samples in [`raw.csv`](../../agda/ca35n/raw.csv).

## 7. Limits

- **A repeat costs its whole key.** For a few places with very long names the scan can be better, because it compares names of the same length directly. In the measured cases this shows in the allocation and not in the time.
- **Reading isn't faster.** It still follows each reference along the list of places, which is quadratic for many different ones.
- The timed plan has 128 blocks without guards. Other plans are only in the comparison.
- `encode` stays opaque, as in CA34T.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the three refused files | Accepted, and refused with the messages they state |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca35n/run.py record'`, and `measure 7 agda/ca35n/raw.csv` | As in sections 5 and 6. By hand, not in CI. The timing used a program that was built before, so that no build ran next to it |
| `mypy --strict agda/ca35n/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca35n/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 7e6261fa…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, the driver, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Write CA34T's text with `write-indexed`.** It never needs more time in what was measured, and many different places no longer cost their square.
2. **Keep the scan as the definition** that says what the text is. The proof connects the two.
3. **Change nothing shared.** A saved text can be read by either step's user, so nothing has to be converted.

No decision of Tim's is needed for this step to land.
