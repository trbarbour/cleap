# Report M216: where an editor's time goes

Task: `doc/TASK-LEAN-AFTER-1635.md`, M216. Base: main b89a8f2a. A study: nothing in the library changes. Tests: `Cleap/Tests/M216Tests.lean`. Trace: `doc/trace/M216.md`. Rules, programs and data: `scripts/m216`.

## 1. Result

**The time went into counting columns, because the test file had all the evidence on one line.** Step [M207](REPORT-M207.md) found that what an editor shows takes 4.3 of 9.2 s with 13 exams. Most of it isn't that information. After a check Lean's server collects all names, for *find uses*. For the two ends of each name it walks from the start of the line. With 147 thousand characters on one line and 1,748 names, it walks the same text again and again.

**With a line break after each line of evidence the wait after an edit falls from 7.4 to 4.6 s**, and nothing is lost:

| From an edit to the end of the check, ms | One line | A line each | No information, one line | No information, a line each |
| --- | ---: | ---: | ---: | ---: |
| 100 days | 1,160 | 1,000 | 937 | 958 |
| 10 exams | 2,520 | 2,098 | 1,864 | 1,946 |
| **13 exams** | **7,404** | **4,556** | 4,358 | 4,552 |

So with a line each, the information for hovers, definitions and uses costs 4 ms with 13 exams, which is less than the scatter.

**Recommendation**: no change to `#logic_neg_confirm`. Whoever writes long evidence into a file should give each line of it a line of its own. A sentence in the user guide would do, and a program that writes evidence should do it. Lean could also count each column once, which would help any long line. Whether to tell its maintainers is Tim's decision.

## 2. The parts

In Lean's own process, medians of five rounds, in milliseconds, 13 exams:

| | One line | A line each |
| --- | ---: | ---: |
| parsing | 171 | 155 |
| evidence, without notes for an editor | 182 | 174 |
| evidence, with notes | 330 | 341 |
| the kernel's check | 3,474 | 3,250 |
| statement and message | 535 | 440 |
| Lean's search for names (`findModuleRefs`), once | **1,355** | **29** |

- The server makes this search twice for a file. Twice 1.3 s is 2.7 s, and the line breaks save 2.8 s.
- The notes themselves, 50,375 of them, cost about 0.15 s.
- **One count for all columns** (`shared`) finds the same names, places and order, and takes 317 ms instead of 1,392, though it runs interpreted and Lean's is compiled. Nearly all of the 317 is the walk over the notes, as it takes 315 with a line each.
- `M216Tests` counts the walk instead of timing it: for 40 days Lean walks 1,263,428 characters on one line, and 35,075 on 41.

What is left is the kernel's check, about 70% of the wait.

## 3. What an editor gets

Nine requests, six files each in Lean's server, in turns: the public command on one line, with a line each, and with no text line much over 100 characters; a command without notes (*blind*) in two layouts; and one whose notes lie on syntax that isn't the user's own (*hidden*).

| The same as the public command on one line | A line each | Narrow | Blind | Hidden |
| --- | ---: | ---: | ---: | ---: |
| hover text and range, 1,527 places | all | all | none | all |
| definition, 1,527 places | all | all | none | all |
| places of the uses, 39 constructors | all | all | none | **none** |

- **All notes are the same in the three layouts**, not only where I asked: place, term and definition, in all nine requests.
- **Edits**: a wrong number in the middle is refused with the same words in each file, and the right one is accepted again. An edit 300 ms after another ends with the answer to the last, in both orders.
- **The first hover after an edit takes what it took**, so no cost moves there: 76 ms instead of 79 with 13 exams. With 120 dense lines the very first takes 170 to 181 ms in all three layouts, and later ones 22.
- **Hidden is rejected.** It is about as fast as a line break, and hovers and definitions still work, but *find uses* finds nothing.
- Memory is the same within 21 MB in each request.

Lean's server was asked as an editor asks it. I haven't looked at an editor's window, and each edit sent the whole file.

## 4. Density and length

Made requests, not run before the rules were fixed: 80 unknowns. `findModuleRefs` on one line, and the wait after an edit:

| Numbers that aren't zero | Lines | Characters | Notes | Search, ms | Kernel, ms | Wait, one line | Wait, a line each |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 5% | 60 | 18,788 | 5,970 | 27 | 1,047 | 1,262 | 1,210 |
| 25% | 60 | 21,406 | 6,013 | 44 | 2,192 | 1,740 | 1,699 |
| 50% | 60 | 23,381 | 6,092 | 31 | 1,947 | 2,138 | 2,080 |
| 100% | 60 | 25,255 | 6,230 | 38 | 2,565 | 2,756 | 2,702 |
| 25% | 30 | 10,332 | 3,020 | 7 | 666 | 1,018 | 1,004 |
| 25% | 120 | 46,558 | 11,980 | 116 | 2,798 | 3,516 | 3,298 |

**Density is the kernel's work**, and hardly changes what an editor needs: a zero has a note as any number has. **Length on one line counts twice**: twice the lines take about four times the search. In the request with 25% and 60 lines every part was slower than in its neighbours, parsing too (30 ms, and 18), so the machine was slower then.

## 5. Expectations

Fixed before the counted runs, in `scripts/m216/PROTOCOL.md`.

| | |
| --- | --- |
| 1. 13 exams: the search takes at least ten times as long on one line | held, 47 times |
| 2. one count finds the same in at most a third of the time | held, 0.23 |
| 3. density changes the search by less than a quarter for each character | **failed**: 1.3 to 2.1 µs; without the slow request 1.3 to 1.5 |
| 4. the same hover, range, definition and uses in all layouts | held |
| 5. 13 exams: a line each saves at least 80% of what blind saves | held, 94% |
| 6. 13 exams: then at most 0.6 s over blind | held, 4 ms |
| 7. no first hover over 100 ms slower | held |
| 8. hidden loses uses, and blind hovers | held |

**No median is over 100 ms slower with line breaks.** Single edits are, against the edit of the same turn on one line: with a line each, 10 exams +199, 25% and 60 lines +102 and +310, 50% +280 (the first edit), 100% +168, 30 lines +143 (the first edit); narrow, 100% +992 and +245, 30 lines +128.

**A mistake of mine, repaired**: in the counted run the comparison of all notes compared two empty lists, since each note lies in a context that my program didn't open. `M216Tests` showed it. I repaired it, had it require the notes to be there, and ran it again for all nine requests (`data/notes.txt`). The times don't depend on it.

## 6. First unmet obligation

With 13 exams the kernel's check is 3.3 of 4.6 s after every edit in the evidence or before it. Nothing here makes that shorter.

## Commands

```
lake build Cleap.Tests.M216Tests
LAKE_ARTIFACT_CACHE=false scripts/m216/run.sh DIR    # about 45 minutes, on a machine that does nothing else
python3 -B scripts/m216/tables.py scripts/m216/data  # the tables, from the recorded runs
```
