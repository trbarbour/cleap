# Report: step M200 (a second change under a first one, over all alternatives)

30 December 2026 · brief: `doc/TASK-LEAN-AFTER-1508.md`, M200 (PR 1570) · base: main 001d87805, Lean 4.36.0 · theory: `Cleap/Bridge/M200Choices.lean` · search and words: `M200Seek.lean` · queries: `M200Client.lean` · tests: `Cleap/Tests/M200Tests.lean` · measurement: `scripts/m200` · trace: `doc/trace/M200.md`

**"Once `x` is `b`, how does `y` have to change?" now has an answer for queries with alternatives and named sums.** All 1,084 answers agree with a full count, and all 834 that can be asked again as a new request get the same line from the installed command.

- **"Exactly" speaks for every alternative**: none has a result nearer (`exact_every`). One alternative that is open takes the word away, also if it could never have a result (`Tests.open_sibling`).
- **It means the same as writing the request again** with the first number in it (`reentered`, proved).
- **A larger first change can make the second one worse, and a still larger one better** (section 1, proved).
- Only the tests use this. No public command, message, limit or default changes.

## 1. What it says

`parcel` is a box for sizes from 2 on or a bag for sizes from 5 on, and each needs its weight. At a size of 2 and a weight of 6:

```
with size = 3: weight: exactly 3 more is enough (9), by alternative 1 of 2
with size = 4: weight: exactly 6 more is enough (12), by alternative 1 of 2
with size = 5: weight: exactly 5 more is enough (11), by alternative 2 of 2
```

So nobody can go from one first number to the next by "more is better". Each first number has its own answer, and this step doesn't choose between them.

**Units stay apart.** The user's first number is a condition in front, and the change is about the second input alone. Nothing adds a size to a weight or calls one pair of changes smaller than another.

## 2. The cases of the brief

| Case | Where | What happens |
| --- | --- | --- |
| Agreement with re-entry | `reentered`; the count | proved, and the same line 834 times |
| Exact over every alternative | `exact_every`; the count | proved; 576 exact answers |
| Ties | `crates` 8 1 with lid 0; `ride` 13 2 with 12 people | "Both are equally far", each with its alternative. If two alternatives have the same number, the first one is named |
| An unread sibling | `unread` 9 2 with most 7 | "2 less is enough (7), by alternative 1 of 2", and no "exactly" |
| A sibling whose searches stop | `hard` 8 1 with cap 4 | the number that is enough, and a bound |
| A named sum | `parcel`, `crates`, `random`, `steps` | as in step M183 |
| Reversing the two inputs | `reversed`; the count | see below |
| A larger first change, a worse second one | `Tests.worse` | 9, 12, 11. The count has 61 such pairs |

**Reversed.** If the first input at `b` needs the second at exactly `n`, then with the second at `n` the first needs no more than `b` (`reversed`, proved). It can need less: with a weight of 12 a size of 3 is enough. All 576 exact answers were asked back:

| Asked back | |
| --- | ---: |
| The second change alone is enough | 324 |
| The same first number | 132 |
| A nearer first number | 120 |
| A farther one | 0 |

`pair_comm` proves that the order in which the two numbers are written doesn't matter.

## 3. How it works

Step M183 fixes the first number in the guards' rows, and step M180 searches over the alternatives and joins their evidence. This step puts the one into the other. The search is step M180's as it is (`M180Seek.seek`). The kernel checks the evidence against the query itself (`chosen_reading`), not against a rewritten one.

Whether the first change is already enough is asked first (`now?`). In 239 questions it is, and then no change of the second is named.

## 4. The count

| Queries | Questions | Exact | Tied alternatives | The first is enough | Same line written again |
| --- | ---: | ---: | ---: | ---: | ---: |
| `ride` | 80 | 39 | 15 | 41 | 39 |
| `pairUp`, four alternatives | 120 | 91 | 70 | 29 | 91 |
| `random` | 320 | 140 | 26 | 76 | 244 |
| `steps` | 96 | 61 | 21 | 19 | 77 |
| `parcel` | 120 | 58 | 0 | 9 | 111 |
| `crates` | 96 | 70 | 0 | 12 | 84 |
| `hard` | 18 | 3 | 0 | 4 | 14 |
| `unread` | 18 | 0 | 0 | 7 | can't be asked |
| `single`, no choice | 216 | 114 | 0 | 42 | 174 |
| Together | 1,084 | 576 | 132 | 239 | 834 |

"Exact" and "tied" count directions. Besides them 1,086 directions have "no number helps", 17 a number that is only enough, and 11 are undecided. Those 28 are all in `hard` and `unread`.

- Without Lean every number from 0 to 160 (`shift`: 400) was tried in each alternative by itself.
- Where the first change is enough, the request written again has a result.
- Without a choice every line is step M183's, letter by letter.
- **Can the judge fail?** It noticed all 2,425 wrong answers that were made from right ones.

## 5. Time

One process with nothing beside it, three rounds in turn, medians in ms: this line alone, and the installed command's whole reply to the request written again.

| Queries | Questions | This line: middle, slowest | Written again: middle, slowest |
| --- | ---: | --- | --- |
| `ride` | 80 | 54, 127 | 79, 184 |
| `pairUp` | 120 | 251, 334 | 416, 490 |
| `parcel` | 120 | 109, 146 | 174, 221 |
| `random` | 40 | 184, 417 | 305, 585 |

**No question is more than 100 ms slower than the installed reply**, and none takes a second. The two aren't the same work: the reply also decides the plain request, and this line would come on top of such a reply. Nothing that exists today gets slower.

## 6. What isn't shown

- An unread alternative stays open as a whole. Step M190A's way around it is for the plain question only.
- Which first number is the best is not asked, and would need a common unit.
- **Whether `#logic_neg_find` should take a first number from the user** is a change to a public command, and Tim's to decide.

## 7. How to check it

`lake build Cleap.Tests.M200Tests` computes the replies again and stops if one changes. `python3 scripts/m200/measure.py tables scripts/m200/data` judges the recorded answers without Lean and prints `summary.txt`. To ask again: `lake build` in `scripts/m200`, then `python3 scripts/m200/measure.py ask DIR` and `time DIR`.
