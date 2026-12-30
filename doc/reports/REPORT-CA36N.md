# Report: step CA36N (one form checked in one pass over the references)

30 December 2026 · Claude for Timothy Barbour · Brief: CA36N in `doc/TASK-AGDA-CA36.md` (PR 1571) · Builds on [CA35T](REPORT-CA35T.md) and [CA35N](REPORT-CA35N.md) · Trace [`doc/trace/CA36N.md`](../trace/CA36N.md) · Base `001d878051e87f7514eb0b44309bd2989dde4260` · Sources [`agda/clients/CA36N/`](../../agda/clients/CA36N), [`agda/test/refused/CA36N/`](../../agda/test/refused/CA36N), [`agda/ca36n/`](../../agda/ca36n)

## 1. Answer

**Yes, one pass over the references is enough.** CA35T's strict reader writes a second text and compares. The new reader writes none. It is proved that both give the same reply for every text and every request: the same results, and the same refusal if there is more than one fault.

| 1,024 different places | Write again | One pass |
| --- | --- | --- |
| In the one form, ms | 1,464 | 1,177 |
| Allocated, MB | 2,569 | 1,499 |
| The second place stands twice, ms | 846 | 580 |

**The index isn't needed for speed at these sizes.** A list of the places that were met gives the same times within their ranges, up to 2,048 places. It allocates up to 28% more.

Version 3 stays private, and nothing shared is changed.

## 2. How it works

In the one form, each new number is that of the next place in the list. So the places are walked beside the references, and no place is looked up by its number.

| A reference | What happens |
| --- | --- |
| A miss, or a number that was met before | Nothing is looked at |
| The next number | The next place is taken. It must not have been met. Only now its key is made |
| Any other number | A fault of the form, or a reference to no place |
| The end | No place may be left |

**After the first fault only the bounds are checked.** CA35T refuses a reference to no place before it refuses the form. So a fault of the form can't end the pass. A fault in the header is still found first, and then the pass isn't made at all.

The places that were met are kept in CA11C's trie by CA35N's key (`indexed`), or in a list that is searched (`scanned`).

## 3. What is proved

| Statement | Name |
| --- | --- |
| **The reader's reply is that of CA35T's strict reader, for every text and every request** | `same-as-strict` |
| The pass says `in-form` just for texts of CA35T's `Canonical`, | `form-right` |
| and names a reference to no place just as CA34T's reader does | `form-right` |
| A place is refused just when it was met before, by either way | `enter-right` |
| Index and list give the same answer | `same-form`, `says-one` |

**Texts that the normaliser leaves as they are** are covered too. A malformed text and one with a reference to no place come back unchanged, but they are refused. "Unchanged" alone is no test of the form.

## 4. Controls

All hold by `refl` for the index and the list, in a module that no other one imports.

| Case | Reply | Name |
| --- | --- | --- |
| A miss and a repeat; no reference at all | Taken | `taken`, `empty` |
| Places in another order, a place twice, a place left over | Other form | `other-order`, `double`, `unused` |
| References to places 2 and 8, of two places | No place 2 | `no-place` |
| **A place twice, and later two references to no place** | The first of those | `both` |
| Another run, with both faults behind it | Other run | `other-run` |
| **Two texts that the normaliser leaves unchanged** | No place; malformed | `unchanged` |
| A place that this request doesn't have | Once: both ways agree. Twice: other form | `kept` |

**Refused:** a text with a place twice (`TwiceIsNoForm`), one with a place left over (`UnusedIsNoForm`), and "other form" where a reference to no place comes later (`NowhereComesFirst`). Each has a passing neighbour. Sixteen planted faults were each refused by a proof.

## 5. Compared

[`run.py`](../../agda/ca36n/run.py) makes the one form in Python and compares, and never makes a pass itself. All 37,850 texts agree, by the index, by the list and by CA35T's reader.

| Texts | Number | Taken | Other form | No place | Header or malformed |
| --- | --- | --- | --- | --- | --- |
| **All with up to 3 places, of two, and up to 4 references** | 7,885 | 121 | 3,158 | 4,606 | 0 |
| CA34T's own, the same said in another way, and changed ones | 29,965 | 3,742 | 5,696 | 4,394 | 16,133 |

Of all of them 25,133 are refused although the normaliser leaves them unchanged. In 4,764 a reference to no place comes behind another fault.

## 6. Counted and measured

Counted by GHC. "Steps to a place" are for writing and for the reply. Times are medians of seven rounds in ms for the whole process, with reading the text and the reply. Ranges are in brackets.

| Text | Way | Keys: steps | Comparisons | Steps to a place | ms | MB allocated |
| --- | --- | --- | --- | --- | --- | --- |
| **1,024 different places** | Write again | 11,672 | – | 1,049,600 | 1,464 (1,332–1,905) | 2,569 |
|  | Index | 11,672 | – | 524,800 | 1,177 (1,017–1,441) | 1,499 |
|  | List | – | 523,776 | 524,800 | 1,158 (1,057–1,497) | 1,698 |
| 2,048 different places | Write again | 24,576 | – | 4,196,352 | 2,641 (2,590–3,812) | 4,928 |
|  | Index | 24,576 | – | 2,098,176 | 2,138 (1,958–2,771) | 2,830 |
|  | List | – | 2,096,128 | 2,098,176 | 2,203 (2,139–2,528) | 3,631 |
| **64 places, each 16 times** | Write again | 496,640 | – | 66,560 | 229 (211–323) | 500 |
|  | Index | 520 | – | 33,280 | 190 (149–197) | 306 |
|  | List | – | 2,016 | 33,280 | 173 (144–211) | 307 |
| **1,024 places, the last reference to no place** | Write again | – | – | 525,825 | 557 (539–617) | 1,113 |
|  | Index | 11,672 | – | – | 538 (521–713) | 1,094 |
|  | List | – | 523,776 | – | 588 (558–603) | 1,293 |
| **1,024 places, the second one stands twice** | Write again | 12,617 | – | 1,049,600 | 846 (789–1,082) | 1,832 |
|  | Index | 970 | – | – | 580 (529–768) | 1,092 |
|  | List | – | 1 | – | 569 (535–740) | 1,092 |
| 1,024 places, the first reference to the last | Write again | 11,672 | – | 1,049,600 | 869 (793–1,105) | 1,832 |
|  | Index | 0 | – | – | 583 (535–763) | 1,092 |
|  | List | – | 0 | – | 552 (531–679) | 1,092 |

- **Repeats cost nothing in the pass.** CA35T's normaliser makes a key for each reference and reads that of a repeat to its end. Here 496,640 steps become 520.
- **After an early fault no more places are compared,** only bounds are read.
- **No gain for a bad last reference.** All of the pass is made before the fault is found, and CA35T doesn't write such a text again. The times overlap. The index reads 11,672 steps of keys that CA35T doesn't.
- **None either if the header is another one.** Neither reader looks at the form.
- **Reading takes most of the time.** The decoder writes what it has read once and compares, to check how the numbers are spelled. That is CA34T's rule for its texts and stays. The pass saves the second writing, not this one.

**Index or list?** The list makes n·(n−1)/2 comparisons, but most end after a few bits. So its times can't be told from the index's here. Bigger tables would show it, and so would places that agree in many bits.

**Live data say nothing about the pass.** They are the same for all three ways, 9.8 MB for 16 places and 105 MB for 2,048, since the peak is in reading the text.

Times come from GHC's runtime, after a warm-up, in mixed order, with a new process each time. Starting and stopping take 5.8 ms. Live data were measured in a further run with GHC's option `-G1` and frequent collections. Limits of 120 s and 3 GB weren't reached. Each number was checked against the account. Counts are in [`recorded.txt`](../../agda/ca36n/recorded.txt), other requests and all ranges in [`times.txt`](../../agda/ca36n/times.txt), samples in [`raw.csv`](../../agda/ca36n/raw.csv).

## 7. Limits

- **Steps to a place for the reply stay quadratic,** as in CA34T. For 2,048 places these are 2.1 million.
- **The costs are counted, not proved.**
- **The time of starting and of reading is in all rows.** So the pass alone gains more than the ratios show.
- The list's worst case, places that differ only in their last bits, wasn't measured.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the four modules and the three refused files | Accepted, and refused with the messages they state |
| A copy of `Controls` with place 3 in place of 2 in `no-place`, by the audit's list of roots | Refused, so the closed proofs are still checked |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca36n/run.py check'`, and `measure 7 agda/ca36n/raw.csv` | As in sections 5 and 6. By hand, not in CI |
| `mypy --strict agda/ca36n/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca36n/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base 001d8780…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Use `strictly-once` with the index in place of CA35T's `strictly`** where a client takes only the one form. The reply is the same, and there is less work in each case but a bad last reference.
2. **Keep CA35T's normaliser** for texts that have to be brought into the form.
3. **Keep version 3 private and change nothing shared.**

No decision of Tim's is needed for this step to land.
