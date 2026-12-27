# Step M121: real derivation lengths

Brief: `doc/TASK-LEAN-AFTER-976.md`, M121. Base: d4b040b4e08da41f331411834f5893cb8300a5ec. No checker, finder, command, limit or default is changed.

## 1. Result

**Until now no derivation of this tree had more than 15 lines.** That holds for 5,312 accepted derivations: 37 in the landed modules, 1,469 from step M23's search, 1,503 from step M30's finder and 2,303 translated by step M88.
Half of a line's references go to the line just before it.

**There are genuine applications with 50 lines and more, without padding.** Two were tried:

| Application | Derivation from | Lines, none to spare |
| --- | --- | --- |
| A bakery's plan for 12 weeks in whole batches, with one batch of oven time too few | step M46's finder as it is, with larger limits | 74 and 75 |
| 7 exams that all clash, in 6 slots | written by a small program. The finder stops | 60 |

**What made the difference is the number of roundings, not the number of guards.** One sum can use any number of guards in a single line. A line is only needed where a row is rounded.

- At its usual limits the finder already stops on ten days of baking, because it keeps at most 60 facts and this needs 71.
- Reading a long derivation from source costs as much as the kernel's check of it. Both take 1 to 6 seconds at 50 to 90 lines. The compiled check takes milliseconds.

## 2. The corpus

`scripts/m121/run.sh DIR` makes it again in five minutes. `lengths.py` works out every derivation again, by code that shares nothing with Lean, and stops at one that it doesn't accept. All were accepted.

| Part | Where it comes from |
| --- | --- |
| `landed` | every constant of the tree whose statement applies `check`, `checkGuards`, `checkValue` or the command's evidence to a derivation without free variables (`Scan.lean`) |
| `m23`, `m30` | the lists recorded by those steps, on the requests of step M30's measurement |
| `m88` | the translations with shared rows, made again by that step's script. `doubled` is its family made against copies |
| `batches`, `exams` | `apps.py`, new here |

50 further statements in the tree are about refused derivations and aren't counted. 546 uses have variables or no value. `Scan.lean` can't see `example`s, since they leave no constant. Derivations of the applications aren't kept in the
repository: `corpus.sha256` says what the script must make.

## 3. Lengths and distances

Median, 90th and 99th percentile, most. "Lines back" is 1 for the line before. "From the start" is 0 for the first line.

| Part | Derivations | Lines | Lines back | From the start | Lines used twice or more |
| --- | --: | --- | --- | --- | --- |
| `landed` | 37 | 3, 6, 10, 10 | 1, 3, 5, 6 | 1, 4, 8, 8 | 0, 1, 2, 2 |
| `m23` | 1,469 | 4, 8, 12, 15 | 1, 3, 5, 10 | 2, 5, 9, 14 | 0, 1, 2, 4 |
| `m30` | 1,503 | 1, 1, 3, 7 | 1, 1, 2, 5 | 0, 0, 4, 6 | 0, 0, 0, 0 |
| `m88` | 2,293 | 2, 4, 6, 10 | 1, 2, 3, 5 | 1, 2, 4, 9 | 0, 0, 0, 1 |
| `m88`, `doubled` | 10 | 12, 12, 12, 12 | 1, 3, 3, 3 | 5, 10, 11, 11 | 2, 2, 2, 2 |
| `batches`, found | 11 | 45, 76, 87, 87 | 27, 62, 82, 86 | 27, 62, 82, 86 | 0, 0, 0, 0 |
| `exams`, written | 8 | 61, 145, 145, 145 | 1, 1, 85, 129 | 40, 104, 140, 144 | 0, 0, 0, 0 |

- **The two applications have opposite shapes.** For `batches` one sum at the end names every line, so half of the references are far from both ends. In `exams` nine of ten references go one line back, and only the last sum looks far back.
- **A lookup from the end of the list helps `exams` and does nothing for `batches`.** At ordinary sizes neither end matters: the lists are too short.
- **Sharing is rare everywhere.** No derivation of the two applications uses a line twice.
- 3 lines of `landed` are used by nothing. They are in step M101's examples of waste.

## 4. The two applications

**Batches.** Bread is sold on the day it is baked, `size` pieces to a batch. For each day `demand ≤ size · batches`, and the batches of all days are at most `time`. In fractions of a batch the time would do. Each day has to be rounded up
by itself, and then the sum is one batch too large.

**Exams.** An unknown is 1 if an exam is in a slot. A user writes `x + y ≤ 1` for each clash and slot, and `1 ≤ …` for each exam. That a slot holds at most one of 7 exams isn't written anywhere. It has to be derived from the pairs, first
for three exams, then for four, and so on: a sum and a division each time. (A user who writes one guard for each slot has no such problem, and one line is enough.)

**No padding** means three things here. Every line is used, no row is derived twice, and no single rounding can be left out. For the last, `lengths.py` replaces a division by its parent row, multiplies everything after it to match, and looks
whether the end still can't hold. Where that worked the rounding was dropped, from the end on, until each was needed. This cost one to four lines.

| Request | Unknowns | Guards | Lines as found or written | None to spare |
| --- | --: | --: | --: | --: |
| 10 days, batches of 12 | 10 | 11 | 7 | 6 |
| 56 days, 12 | 56 | 57 | 45 | 45 |
| 56 days, 20 | 56 | 57 | 48 | 46 |
| 70 days, 12 | 70 | 71 | 57 | **53** |
| 84 days, 20 | 84 | 85 | 74 | **74** |
| 84 days, 12 | 84 | 85 | 76 | **75** |
| 91 days, 24 | 91 | 92 | 87 | **86** |
| 5 exams, 4 slots | 20 | 45 | 25 | 24 |
| 7 exams, 6 slots | 42 | 133 | 61 | **60** |
| 10 exams, 9 slots | 90 | 415 | 145 | **144** |

This says that no single rounding can go. It doesn't say that no shorter derivation exists.

`Cleap/Bridge/M121Long.lean` has both as functions of the problem. `baked_lines` and `placed_lines` give the lengths for every size: one more than the days, and `2 · (slots - 1) · slots + 1`. In `M121Tests` the kernel accepts 57 lines for 56 days and 61
for 7 exams, and refuses the same lines where the bakery has enough time. `bakery`, ten days, goes through `#logic_graph`, `#logic_neg_table` and `#logic_neg_confirm`.

## 5. Failures

| What | How it ended |
| --- | --- |
| Finder at its usual limits, `batches` | found for 5 days only. From 10 days on it stops at 60 facts, in four cases it also ran out of its 1,000 divisors |
| Finder at 50 rounds, 100,000 steps, 2,000 facts and 100,000 divisors, `batches` | found for all 11, in up to 6 s |
| Finder at either limits, `exams` | found for 3 exams only. From 4 exams on it says that no new fact turns up. Its cuts divide one row, and here a sum of several has to be divided |
| `#logic_graph` on a plan for 40 days | works, 19 s for the module |
| `#logic_graph` on a plan for 56 days | stops at the usual heartbeats. Without that limit it stops at the recursion depth |

So the long derivations here are about rows. Through the public commands I got as far as 40 days for the graph, and confirmed ten.

## 6. Reading and checking

One derivation after another on an idle machine, medians of three, in ms. "Read" is parsing and elaborating the derivation as source text. "Kernel" is `check n rows D = none` by `rfl`, with the request and the derivation written out.

| Request | Lines | Characters | Read | Make the term by program | Kernel | Compiled check |
| --- | --: | --: | --: | --: | --: | --: |
| 10 days | 6 | 515 | 25 | 0.0 | 33 | 0.1 |
| 56 days, 12 | 45 | 9,728 | 1,127 | 1.7 | 1,036 | 2.3 |
| 84 days, 20 | 74 | 22,122 | 3,979 | 6.2 | 2,368 | 5.8 |
| 91 days, 24 | 86 | 27,422 | 6,073 | 8.5 | 2,781 | 8.4 |
| 5 exams | 24 | 2,796 | 189 | 0.1 | 222 | 0.4 |
| 7 exams | 60 | 11,285 | 1,777 | 2.5 | 1,585 | 2.5 |
| 10 exams | 144 | 49,471 | 10,578 | 11.0 | 8,242 | 12.4 |

- Most of a derivation's text is its rows, `lines · unknowns` numbers. That, and not the number of lines alone, sets both times.
- **A derivation given by a program or a function needn't be read at all.** The term is there in milliseconds, and only the kernel's time is left.
- The kernel's memory wasn't measured.

## 7. What this suggests

1. A study of longer derivations now has two families of any size, of opposite shape. It should use both.
2. A checker with a faster lookup would gain little on what the tree has today: half of its references go one line back, in lists of 15 lines at most.
3. The limit of 60 facts is what a user would meet first, at ten independent roundings. Dividing each guard once before the search (step M56) would do on `batches` what the facts do now. I haven't tried it.

**First unmet obligation:** a plan of 56 days through `#logic_graph`. Until that works, no public command reaches a derivation of 50 lines for this application. Whether users ask such questions isn't known either: both applications are mine.

## 8. Checks

On d4b040b4, all exit 0: `lake build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the seven `scripts/check-*.sh`, `value_readers.py`, `import-bounds.py`, `mypy --strict` on both Python files, and `scripts/m121/run.sh --times`.
The theorems use at most `propext` and `Quot.sound`. Left to CI: `scripts/test-checks.sh`.
