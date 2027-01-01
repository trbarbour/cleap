# Report M203: long evidence, checked in pieces

Brief: `doc/TASK-LEAN-AFTER-1508.md`, M203. Rules fixed before the counted run: `scripts/m203/PROTOCOL.md`. Base: main 001d8780 (#1569). Study only: no public command, limit, default or form of evidence changes.

## 1. Result

- **Pieces alone save little.** With today's functions, a check put together from lemmas takes 0.87 of the time over 13 long requests, and 1.14 over short ones.
- **Functions written for the kernel save most.** One computation with them takes 0.28 of today's check, and the whole command 0.33. For 10 exams that is 1.9 s instead of 7.9 s. Eight new requests take 0.38, and 623 short ones 0.74.
- **Pieces add nothing measurable to those functions**: 0.97 of the one computation for long requests, 1.01 for new ones. The limit was 0.9. They leave 14 to 46 new constants instead of 2.
- **Three of nine conditions failed**, one of them that pieces are worth their lemmas. Evidence with a wrong *first* line is answered up to 0.6 s later in one computation, up to 1.1 s later in pieces. And in the counted version the one computation stopped at Lean's recursion depth for 13 exams, which today's command accepts. I found the cause and repaired it (section 5).

**If one of these is adopted, I'd take the one computation, `#m203_one`.** It has no intermediate lemmas, no tables, and no reader that has to guess. Changing `#logic_neg_confirm` is Tim's decision.

All commands gave the same words, the same final theorem about the original query and the same axioms, `propext` and `Quot.sound`.

## 2. Where the kernel's time goes

Checking that the evidence has its type takes 1 to 12 ms. Reading it takes 0.2 s at most (step M195). The rest is computation. Medians added up over the 13 long requests, for today's functions cut into lemmas:

| | Today's functions | New functions |
| --- | ---: | ---: |
| following the lines | 11.2 s | 1.8 s |
| the rows of the request | 8.0 s | 3.1 s |
| the lines without their zeros | 0.9 s | 1.1 s |
| all else, with the final theorem | 0.6 s | 0.6 s |

- **Following the lines** is mostly looking rows up. A line names a row by its number, and the kernel walks down a list to it. In a trial, 409 lookups for 9 exams took 2.8 of 3.0 s.
- **The rows of the request** are slow because each unknown is a position in the context, which has to be counted.

So the new functions keep rows in a balanced tree, and count positions with the kernel's own numbers. They are written with recursors, which it unfolds in one step. `confirmFast_eq` proves that the answer is that of `confirm`, for every request and all evidence.

## 3. The four ways

- *Split*: today's functions in lemmas: the rows, the lines without zeros, each eight lines, the last row, and a final theorem.
- *One*: one computation with the new functions.
- *Pieces*: the new functions in the same lemmas.
- *Control*: today's command a second time in each round.

**The command from its syntax to its message**, medians of six rounds in ms:

| Request | Today | Control | Split | One | Pieces |
| --- | ---: | ---: | ---: | ---: | ---: |
| 28 days | 252 | 250 | 221 | 112 | 117 |
| 45 days | 521 | 523 | 458 | 208 | 218 |
| 70 days | 1,138 | 1,117 | 1,001 | 385 | 418 |
| 91 days | 1,732 | 1,798 | 1,640 | 583 | 632 |
| 100 days | 2,272 | 2,241 | 2,030 | 1,045 | 869 |
| 5 exams | 311 | 323 | 288 | 145 | 145 |
| 7 exams | 1,287 | 1,281 | 1,059 | 453 | 449 |
| 9 exams | 4,471 | 4,315 | 3,679 | 1,158 | 1,103 |
| 10 exams | 7,864 | 7,958 | 6,924 | 1,795 | 1,642 |
| dense, 28 unknowns | 274 | 263 | 224 | 139 | 129 |
| dense, 56 unknowns | 1,104 | 1,070 | 924 | 472 | 412 |
| dense, 90 unknowns | 2,662 | 2,606 | 2,354 | 1,101 | 1,080 |
| filled, 26 unknowns | 291 | 298 | 257 | 145 | 145 |
| **long, together** | **24,179** | **24,043** | **21,060** | **7,741** | **7,360** |
| long, to today | 1.000 | 0.994 | 0.871 | 0.320 | 0.304 |
| 40 days, new | 430 | 428 | 374 | 181 | 190 |
| 82 days, new | 1,525 | 1,432 | 1,332 | 503 | 541 |
| 110 days, new | 2,522 | 2,565 | 2,400 | 775 | 984 |
| 6 exams, new | 738 | 723 | 582 | 280 | 270 |
| 8 exams, new | 2,538 | 2,554 | 2,171 | 834 | 723 |
| dense, 44 unknowns, new | 1,024 | 1,030 | 882 | 462 | 398 |
| dense, 84 unknowns, new | 2,357 | 2,585 | 2,304 | 1,034 | 1,007 |
| filled, 60 unknowns, new | 567 | 572 | 470 | 248 | 232 |
| **new, together** | **11,701** | **11,889** | **10,514** | **4,318** | **4,346** |
| new, to today | 1.000 | 1.016 | 0.899 | 0.369 | 0.371 |

**These times leave out turning the text into syntax**, and so do all times of commands below. The protocol counts it, and my program didn't, which the review of the pull request found. It is the same work for each way, so I measured it by itself afterwards, six times: 3 to 94 ms, for 10 exams 64. With it:

| To today | Text to syntax, together | One | Pieces |
| --- | ---: | ---: | ---: |
| long | 236 ms | 0.327 | 0.311 |
| new | 183 ms | 0.379 | 0.381 |
| 623 short | 240 ms | 0.741 | 0.846 |

No difference between two ways changes, and no condition.

**The check alone**, with all intermediate lemmas and tables:

| Together, to today | Split | One | Pieces |
| --- | ---: | ---: | ---: |
| long, the check in the command | 0.871 | 0.278 | 0.270 |
| long, every new constant checked again by the kernel | 0.859 | 0.273 | 0.273 |
| long, heartbeats | 1.055 | 0.289 | 0.371 |
| new, the check in the command | 0.840 | 0.319 | 0.323 |
| new, every new constant checked again by the kernel | 0.904 | 0.336 | 0.322 |
| new, heartbeats | 1.057 | 0.352 | 0.455 |

- `one` and `pieces` take less than today for each of the 21 requests.
- **Short requests**: split 1.139, one 0.738, pieces 0.844, control 0.998. One of 623 is slower with one computation, by 0.6 ms.
- **Imports.** The new functions with their proofs are a file of 12.6 MB, and the module of today's command has 1.1 MB. A file that imports both took no longer than one that imports the second: 1.28 and 1.38 s, which is scatter.
- **Memory.** The peak of the process is lower for each of three requests. For 10 exams it is 3,252 MB today, 2,182 for one computation and 2,063 in pieces. Without any check it is 1,946.

I haven't measured another kernel. Step I47 found that one keeps what it has worked out until a proof ends. So pieces may help there, but nothing here shows it.

## 4. Wrong evidence

The same words in all cases. From syntax to message, medians of two rounds, together:

| | Today | One | Pieces |
| --- | ---: | ---: | ---: |
| long, first line wrong | 5.6 s | 5.9 s | 8.0 s |
| long, last line wrong | 69.0 s | 45.9 s | 45.9 s |
| new, first line wrong | 3.5 s | 3.4 s | 4.9 s |
| new, last line wrong | 32.6 s | 21.8 s | 22.6 s |

Today's check stops at the wrong line. The new functions make all rows and both trees first. **Medians over 100 ms slower**, all with a wrong first line and in both rounds:

| Request | One | Pieces |
| --- | ---: | ---: |
| 10 exams | +636 ms | +1,102 ms |
| 9 exams | +262 | +434 |
| 7 exams | +143 | +173 |
| 100 days | | +338 |
| 91, 70, 45 days | | +161, +114, +151 |
| 110 days, new | +286 | +475 |
| 82 days, new | +107 | +305 |
| 8 exams, new | +203 | +309 |
| 6 exams, new | | +133 |

With right evidence no way was over 100 ms slower. The control was, once: the new dense request over 84 unknowns, +228 ms.

**Nothing is left behind.** The pieces are added to an environment of their own, and the command gets it only with the last one. `M203Tests` counts the constants after a wrong first line, a wrong last line, a wrong line on either side of a block's edge, evidence of a wrong width, a missing rule and a stopped check. What `Meta` reads for the pieces is a guess: eight wrong readings were all noticed by the kernel, and then the one computation decides.

## 5. The recursion depth

With Lean's ordinary limits, today's command accepts all six large requests, of 160 to 300 days and 11 to 13 exams. So do split and pieces. **The one computation stopped at 13 exams**: "The check stopped at the recursion depth limit."

The cause was `grow`, which makes the tree. It gave each half the rest of the list as "the rest of the rest of …". The kernel worked that out from the end, so its recursion grew with the number of places: 1,552 levels for a tree of 4,096 places, where Lean allows 512. Now each half is taken apart before the next one begins. The least depth that the kernel needs, by request:

| | 28 days | 45 | 70 | 100 | 5 exams | 7 exams | dense, 90 unknowns |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| today | 17 | 17 | 20 | 27 | 17 | 17 | 17 |
| one, as counted | 25 | 49 | 97 | 97 | 49 | 97 | 25 |
| one, repaired | 17 | 25 | 37 | 52 | 17 | 17 | 17 |

What is left grows with the longest sum in the evidence, about half a level for each row that one line adds up, and today's a quarter. A bakery's last line adds up a row for each day. Many lines alone don't matter: 1,200 short ones are accepted. **So one computation reaches the limit at a line that adds up about 1,000 rows, and today's at about 2,000.** (Corrected in step M203A. This section had said that the number of lines decides.)

**The second run**, with the repaired function, the same inputs and conditions:

| | Today | Control | One | Pieces |
| --- | ---: | ---: | ---: | ---: |
| long, right | 26.9 s | 0.980 | 0.296 | 0.296 |
| new, right | 13.2 s | 0.986 | 0.374 | 0.334 |
| 623 short, right | 19.4 s | 0.996 | 0.741 | 0.824 |
| long, first line wrong | 4.2 s | | 1.076 | 1.410 |
| long, last line wrong | 52.3 s | | 0.643 | 0.650 |
| new, first line wrong | 2.7 s | | 0.937 | 1.275 |
| new, last line wrong | 23.6 s | | 0.714 | 0.691 |

- **All six large requests are accepted by each command.** 13 exams take 38.2 s today and 5.0 s with one computation.
- **A wrong first line is still noticed later**, so condition 6 fails again. Medians over 100 ms slower with one computation: 10 exams +353 ms, 9 exams +228, 7 exams +111, 100 days +108, and of the new ones 8 exams +143 and 110 days +133. In pieces: 10 exams +592, 9 exams +449, 7 exams +125, 100, 91 and 70 days +223, +215 and +160, and of the new ones 110 and 82 days +298 and +172, 8 exams +251.
- For right evidence only the control was over 100 ms slower, at 110 days.
- For the new requests pieces took 0.894 of one computation, mostly at one dense request. For the long ones it was 1.002, so I don't build on it.
- With the time from text to syntax, one computation takes 0.302 for the long requests, 0.382 for the new ones and 0.744 for the short ones.
- I didn't measure the check alone, memory, imports or the editor again.

## 6. An editor

At 100 days and 9 exams, `#m203_pieces` and today's command give the same hover and definition at all 1,469 places asked, and the same uses. A control that tells an editor nothing agrees at none. A check after an edit takes 1.4 instead of 3.0 s for 100 days, and 1.8 instead of 6.3 s for 9 exams. I asked Lean's server, and haven't looked at an editor's window. `#m203_one` has the same reader, and I didn't ask for it separately.

## 7. Conditions

As counted, before the repair:

| | |
| --- | --- |
| 1. the same words, statement and axioms, and nothing left after a refusal | held, but for the stop in 7 |
| 2. the whole command at most 0.7 of today | held: one 0.327 and 0.379, pieces 0.311 and 0.381 |
| 3. pieces at most 0.9 of one computation | **failed**: 0.971 and 1.014 |
| 4. short requests at most 1.02 | held: one 0.738, pieces 0.844 |
| 5. all checks of the kernel together less than today's, for each request | held |
| 6. no median over 100 ms slower | **failed for a wrong first line** (section 4); held for right evidence and a wrong last line |
| 7. nothing stops that today's command accepts | **failed**: one computation at 13 exams; the repaired one held |
| 8. memory at most 1.05 | held: at most 0.91 |
| 9. the same for an editor | held |

Condition 3 asks whether pieces are worth their lemmas. They aren't, for time. The figures of the first run are of commit 4eb400669.

## 8. First unmet obligation

**The rows of the request.** They are now the largest part of the check, 3.1 of 6.6 s, and the reason why a wrong first line is noticed later.

## Commands

```
lake build Cleap.Tests.M203Tests
LAKE_ARTIFACT_CACHE=false scripts/m203/run.sh DIR      # about an hour and three quarters, on a machine that does nothing else
LAKE_ARTIFACT_CACHE=false scripts/m203/again.sh DIR    # about 50 minutes
python3 -B scripts/m203/summary.py                     # the tables, from the recorded runs
```
