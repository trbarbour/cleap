# Report: step CA37N (references followed without repeated walks)

31 December 2026 · Claude for Timothy Barbour · Brief: CA37N in `doc/TASK-AGDA-CA37.md` (PR 1637) · Builds on [CA36N](REPORT-CA36N.md) and [CA34T](REPORT-CA34T.md) · Trace [`doc/trace/CA37N.md`](../trace/CA37N.md) · Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1` · Sources [`agda/clients/CA37N/`](../../agda/clients/CA37N), [`agda/test/refused/CA37N/`](../../agda/test/refused/CA37N), [`agda/ca37n/`](../../agda/ca37n)

## 1. Answer

**The repeated walks can go, with the same reply for every text and request. But a client doesn't notice it at these sizes.** The places are put into a small tree once, and each reference then takes about log₂ n steps.

| 1,024 places, each referred to once | Along the list | In the tree |
| --- | --- | --- |
| Steps for all references | 524,800 | 11,264, and 1,033 to make the tree |
| Following the references alone, ms | 4.6 | 0.5 |
| **The whole reader, ms** | **1,055** (1,037–1,292) | **1,082** (1,001–1,176) |

Reading the text takes nearly all of the time. The walks are about half a percent of it, by the second row.

**The crossover is at 8 to 24 places,** if each place is referred to once. Below that the list is as fast or faster. For one reference alone the list is never slower, since the tree has to be made first.

Version 3 stays private, and nothing shared is changed.

## 2. How it works

CA34T's format names a place by its number in a list of places. CA36N's strict reader checks the form in one pass and then follows the references. For this it walks along the list from its start for each one.

Here the places are joined two by two, and again, until one tree is left. Each join knows how many places are on its left, so a number leads straight down. Nothing is worked out for an entry that nobody asks for.

The same is done for CA34T's lenient reader. The strict one refuses reversed references and unused places before it follows any reference, so these cases only reach the reply phase in the lenient one.

## 3. What is proved

| Statement | Name |
| --- | --- |
| **The strict reader's reply is that of CA36N's, for every text and every request** | `same-as-once` |
| So it is that of CA35T's strict reader | `same-as-strict` |
| The lenient reader's reply is that of CA34T's | `same-as-seen` |
| The tree gives for each number what the list gives, and nothing for a number behind the end | `fetch-right` |
| **With at most 2ᵏ places a reference passes at most k joins** | `few-steps` |

**Refusals are part of the reply.** So their order is proved as well: a fault of the header first, then a reference to no place, and of several the first one, and then the form.

`few-steps` counts joins in the tree. That is a formal limit on the walk, not on time.

## 4. Controls

All hold by `refl`, in a module that no other one imports.

| Case | Name |
| --- | --- |
| The tree of five places, what is found, and nothing behind the end | `the-tree`, `found`, `nowhere-else` |
| Joins that are passed, and at most six of 64 places | `joins`, `joins-of-64` |
| Taken; references in reverse order | `taken`, `reversed` |
| **A late reference to no place, and one more behind it** | `late` |
| Another run, with faults behind it; malformed | `other-run`, `malformed` |

**Refused:** a tree with a wrong count on the left (`WrongCount`), fewer joins than there are (`TooFewJoins`), and the second of two references to no place as the refusal (`SecondFirst`). Each has a passing neighbour. Sixteen planted faults were each refused by a proof.

## 5. Compared

[`run.py`](../../agda/ca37n/run.py) says from an account in Python what each reader must reply. All 37,809 texts agree, for both readers, as they were and with the tree.

| Texts | Number |
| --- | --- |
| Taken by both readers | 3,879 |
| Taken by the lenient one alone | 8,831 |
| **Refused for a reference to no place** | 8,991 |
| … with more than one such reference | 1,905 |
| … with a fault of the form besides | 5,115 |
| Refused for the header, or malformed | 16,108 |

Following references alone was compared with Python's own lists too: 4,525 lists of references to 0 to 70 places, 1,442 of them with one to no place.

## 6. Counted and measured

**Steps, counted by GHC.** "Worked out" is how many places have their reply made.

| Text | Reader | Along the list | In the tree | Joins made | Worked out, both ways |
| --- | --- | --- | --- | --- | --- |
| 1,024 places, each once | Both | 524,800 | 11,264 | 1,033 | 1,024 |
| 2,048 places, each once | Both | 2,098,176 | 24,576 | 2,058 | 2,048 |
| **1,024 places, the last one first** | Lenient | 524,800 | 11,264 | 1,033 | 1,024 |
|  | Strict: other form | 0 | 0 | 0 | 0 |
| **1,024 places, each 8 times** | Both | 4,198,400 | 90,112 | 1,033 | 1,024 |
| 64 places, each 64 times | Both | 133,120 | 28,672 | 69 | 64 |
| **1,024 places, and at last a reference to no place** | Lenient | 525,825 | 11,275 | 1,033 | 0 |
|  | Strict | 0 | 0 | 0 | 0 |
| 1,024 places, only the last one is needed, 1,024 times | Lenient | 1,048,576 | 11,264 | 1,033 | **1** |
| 1,024 places, only the first one is needed, once | Lenient | 1 | 11 | 1,033 | **1** |

- **Unused entries stay untouched.** A place is worked out once if it is needed, and not at all otherwise, by both ways.
- **The strict reader finds a late reference to no place in its pass,** so it follows none and makes no tree. There is nothing to gain for such texts.

**Whole reader.** Medians of seven rounds in ms, ranges in brackets.

| Text | Reader | List: ms | Tree: ms | List: MB allocated | Tree: MB |
| --- | --- | --- | --- | --- | --- |
| 1,024 places, each once | Strict | 1,055 (1,037–1,292) | 1,082 (1,001–1,176) | 1,503 | 1,482 |
| 2,048 places, each once | Strict | 2,033 (1,938–2,194) | 2,027 (1,926–2,303) | 2,830 | 2,747 |
| 1,024 places, the last one first | Lenient | 1,085 (1,029–1,249) | 1,037 (1,026–1,135) | 1,500 | 1,480 |
| 1,024 places, each 8 times | Strict | 1,147 (1,102–1,169) | 1,111 (1,074–1,675) | 1,939 | 1,773 |
| 64 places, each 64 times | Strict | 173 (157–197) | 165 (157–241) | 382 | 378 |
| 1,024 places, at last one to no place | Lenient | 561 (533–654) | 585 (540–691) | 1,113 | 1,092 |
| 1,024 places, only the last one, 1,024 times | Lenient | 561 (539–763) | 569 (538–825) | 1,139 | 1,098 |

**All ranges overlap.** The tree allocates 1 to 9% less. Live data are the same to the last digit shown, 57 MB for 1,024 places, since the peak is in reading the text.

**The crossover, with the references alone.** Each place holds a number, and following is repeated 262,144 divided by the number of places. Medians in ms.

| Places | Each once: list | Tree | The last one alone: list | Tree | The first one alone: list | Tree |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | 105 | 108 | 102 | 114 | 106 | 110 |
| 4 | 70 | 100 | 49 | 54 | 22 | 47 |
| 8 | 93 | 93 | 44 | 58 | 13 | 33 |
| 16 | 102 | 99 | 37 | 51 | 8 | 24 |
| **24** | 120 | **99** | 49 | 49 | 7 | 23 |
| 32 | 127 | 117 | 32 | 49 | 6 | 24 |
| 64 | 186 | **118** | 33 | 41 | 6 | 21 |
| 256 | 400 | **141** | 39 | 51 | 5 | 20 |
| 1,024 | 1,184 | **138** | 40 | 49 | 6 | 19 |

Allocation crosses at the same place: 133 MB and 147 MB at 16 places, 175 MB and 149 MB at 24.

**Method.** The pinned Agda with its own GHC flags. One warm-up, then seven rounds in mixed order, a new process each time, on a machine where nothing else ran. Starting and stopping take 5.4 ms. Live data were measured in one more run each, with GHC's option `-G1` and frequent collections to the end. The limits of 120 s and 3 GB weren't reached. Each reply was checked. Counts are in [`recorded.txt`](../../agda/ca37n/recorded.txt), all requests and ranges in [`times.txt`](../../agda/ca37n/times.txt), samples in [`raw.csv`](../../agda/ca37n/raw.csv).

## 7. Limits

- **The number of joins is proved, and time and allocation are only measured.**
- **Up to 2,048 places were measured.** Walking grows with the square, so far larger texts would show it. Reading takes about a millisecond for each place.
- The crossover holds for entries that are at hand. It doesn't depend on what a place costs to work out, since both ways do that equally often.

## 8. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the three refused files | Accepted, and refused with the messages they state |
| A copy of `Controls` with one wrong number, by the audit's list of roots | Refused, so the closed proofs are still checked |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca37n/run.py check'`, and `measure 7 agda/ca37n/raw.csv` | As in sections 5 and 6. By hand, not in CI. The parts were run one after the other with the same functions |
| `mypy --strict agda/ca37n/run.py` | Passed |
| `agda/caf2/run.sh roots $(grep '^clients' agda/ca37n/roots.txt)` | Compatible core |
| `python3 agda/caf3/gate.py inventory --base d9903a84…` and `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

**Trusted for sections 5 and 6 only:** the reader of requests, Agda's compiler, GHC and the Python account. No module declares a primitive or binds a builtin.

## 9. Recommendation

1. **Don't change a reader for this alone.** The walks aren't what a client waits for.
2. **Use `strictly-quickly` where texts with many thousand places are expected,** or where a table of places is kept and followed many times. The reply is the same.
3. **To make reading faster, look at the decoder,** which takes nearly all of the time.
4. **Keep version 3 private and change nothing shared.**

No decision of Tim's is needed for this step to land.
