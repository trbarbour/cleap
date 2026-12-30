# Report M195: the evidence reader when it hands over to Lean, and in an editor

Brief: `doc/TASK-LEAN-AFTER-1440.md`, M195. Rules fixed before the counted run: `scripts/m195/PROTOCOL.md`. Base: main 9af8c368 (#1504), where `#logic_neg_confirm` reads written-out evidence directly (step M176A). Study only: no command, reader, limit or rule changes.

## 1. Result

- **I found no lasting slowdown when the reader hands evidence over to Lean.** The 13 original requests take 0.999 of the time before, and so does a control that compares the old command with itself. The reader's own work before it hands over takes 1 to 19 ms, at most 0.4% of a command.
- **One of step M176A's two limits is broken again.** One median is over 100 ms slower: 100 days, +122 ms. The reader's work there takes 12 ms.
- **An editor shows the right thing at long evidence.** Hover and definition are the same as before at all 2,477 places asked, in evidence of up to 113 lines. It also waits less: a hover takes a quarter to three fifths of the time, and a check after an edit a quarter to four fifths.
- **Redefined notation keeps its meaning**, also when it is `scoped`, and so does evidence with a computed part.

**Step M176A's failures stay as they are**: 1.083 together where 1.03 was allowed, and six medians over 100 ms slower. The figures here stand beside them.

## 2. Evidence that is left to Lean

The 13 requests of step M176A with a call as the last word: the reader sees everything, then Lean elaborates it. Whole command, 12 rounds in two processes. *Control* is the command as it was, a second time in each round.

**As step M176A counted it**, the sum of the medians to that of the command before, and how many medians are over 100 ms slower:

| Rounds | Now | Slower | Control | Slower |
| --- | ---: | ---: | ---: | ---: |
| 1 to 3 | 1.003 | 2 | 1.008 | 3 |
| 4 to 6 | 0.989 | 1 | 0.997 | 1 |
| 7 to 9 | 1.003 | 2 | 0.989 | 1 |
| 10 to 12 | 0.994 | 0 | 1.003 | 3 |
| **all 12** | **0.999** | **1** | **0.999** | **0** |

Step M176A had three rounds. **With three rounds the old command breaks the 100 ms limit against itself every time**, so that limit can't tell the two commands apart then.

**For each request**, medians in ms, and the median of the differences within a round:

| Request | Before | Now | Control | Now less before | Slower in | Control less before | Slower in |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 28 days | 496 | 502 | 496 | +8 | 8 of 12 | -4 | 5 of 12 |
| 45 days | 1,622 | 1,619 | 1,624 | +2 | 6 of 12 | +8 | 8 of 12 |
| 70 days | 3,907 | 3,917 | 3,921 | +0 | 6 of 12 | -10 | 6 of 12 |
| 91 days | 6,355 | 6,285 | 6,331 | +23 | 7 of 12 | -24 | 5 of 12 |
| 100 days | 7,572 | 7,695 | 7,586 | +77 | 9 of 12 | +68 | 8 of 12 |
| 5 exams | 478 | 489 | 490 | +7 | 9 of 12 | +5 | 8 of 12 |
| 7 exams | 2,604 | 2,574 | 2,550 | -9 | 4 of 12 | -17 | 4 of 12 |
| 9 exams | 8,552 | 8,623 | 8,580 | +46 | 6 of 12 | +60 | 7 of 12 |
| 10 exams | 14,292 | 14,231 | 14,331 | -138 | 4 of 12 | +29 | 7 of 12 |
| dense, 28 unknowns | 477 | 469 | 473 | -11 | 4 of 12 | -7 | 4 of 12 |
| dense, 56 unknowns | 1,584 | 1,567 | 1,560 | -9 | 4 of 12 | -10 | 5 of 12 |
| dense, 90 unknowns | 3,484 | 3,389 | 3,434 | -7 | 6 of 12 | -9 | 6 of 12 |
| filled, 26 unknowns | 507 | 525 | 508 | +4 | 8 of 12 | +4 | 8 of 12 |

- **100 days is the one median over 100 ms**, 7,572 to 7,695 ms. Within a round the difference is +77 ms, and +68 for the control. I can't say more about it from times.
- **Six new requests** that no step had measured: 1.004 together, control 1.011, no median over 100 ms over all six rounds.

**What the reader adds** is its look at the syntax up to the last word. Timed alone it takes 1.1 ms for 28 days, 12.0 for 100 days, 11.8 for 9 exams and 18.9 for 10 exams: 0.06 to 0.38% of the command. After that the same code runs as before.

## 3. Elaboration and the kernel

The same written-out text, elaborated by Lean and by the reader. Medians of six rounds in ms:

| | Evidence, by Lean | by the reader | without an editor's information | Kernel's check, Lean's term | the reader's term | Rest, Lean's | the reader's |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 28 days | 261 | 15 | 8 | 289 | 272 | 12 | 6 |
| 45 days | 1,256 | 35 | 17 | 633 | 641 | 55 | 22 |
| 70 days | 2,891 | 62 | 31 | 1,091 | 1,046 | 119 | 48 |
| 91 days | 5,298 | 97 | 49 | 1,908 | 1,890 | 253 | 95 |
| 100 days | 5,953 | 112 | 55 | 2,050 | 1,995 | 288 | 101 |
| 5 exams | 196 | 16 | 10 | 330 | 332 | 9 | 6 |
| 7 exams | 1,381 | 58 | 32 | 1,318 | 1,310 | 67 | 28 |
| 9 exams | 4,370 | 128 | 74 | 4,269 | 4,190 | 241 | 105 |
| 10 exams | 7,363 | 201 | 118 | 7,756 | 8,502 | 464 | 206 |
| dense, 28 unknowns | 183 | 13 | 8 | 295 | 288 | 9 | 6 |
| dense, 56 unknowns | 529 | 23 | 14 | 1,330 | 1,322 | 23 | 12 |
| dense, 90 unknowns | 849 | 35 | 24 | 2,801 | 2,601 | 35 | 19 |
| filled, 26 unknowns | 217 | 15 | 9 | 322 | 322 | 11 | 6 |
| **all 13 together** | 30,748 | 812 | 450 | 24,391 | 24,712 | 1,587 | 660 |
| six new requests together | 12,661 | 288 | 176 | 7,764 | 7,675 | 567 | 263 |

- **The reader takes 2.6% of Lean's time** for the evidence, and allocates 1.7%. Nearly half of its time goes into what an editor shows: at most 83 ms, for 10 exams.
- **The kernel's check is now nearly all of a long confirmation.** It takes the same for both terms: 1.013 together, and 0.989 for the new requests.
- The *rest* is the statement, the theorem and the message. It takes less than half with the reader's term. I haven't looked for the reason.

**Medians over 100 ms slower**, each named as the rules ask:

| Part | Request | Slower by |
| --- | --- | ---: |
| kernel's check, the reader's term | 10 exams | 746 ms, in five of six rounds |
| the same, without an editor's information | 10 exams, 95 days, 91 days | 809, 346, 119 ms |
| evidence left to Lean, elaborated after the reader's look | 95 days | 189 ms, in five of six rounds |

The checks get equal terms, so I counted their allocations for 10 exams and 95 days: the check of the reader's term makes slightly fewer, by 0.4 and 1.0%. For evidence left to Lean the numbers are equal. So more work of that kind isn't the reason. What is, I don't know.

## 4. An editor at long evidence

`editor.py` asks Lean's server at every place in the first and last line and at 300 others. *Blind* is a control, a command whose reader tells an editor nothing:

| | 28 days | 100 days | 9 exams | dense, 90 unknowns |
| --- | ---: | ---: | ---: | ---: |
| lines | 29 | 101 | 113 | 20 |
| places asked | 494 | 926 | 543 | 514 |
| **the same hover and definition, now and before** | **494** | **926** | **543** | **514** |
| the same hover, blind and before | 0 | 0 | 0 | 0 |
| numbers asked, and those that show the number with its type | 352, 352 | 692, 692 | 444, 444 | 467, 467 |
| wait for a hover, before / now, ms | 9.3 / 5.3 | 94 / 24 | 87 / 23 | 19 / 6.3 |
| check after an edit, before / now, s | 0.85 / 0.53 | 12.0 / 3.3 | 11.3 / 5.2 | 3.9 / 3.2 |
| memory of the file's process, before / now, MB | 150 / 147 | 334 / 227 | 297 / 196 | 242 / 214 |

- **"Find references" is complete**: for each of `.guards`, `.sum`, `.div`, `.row` and `.line` it finds as many uses as the text has, up to 297.
- Waits are medians, on a machine that does nothing else.
- I asked the server, and haven't looked at an editor's window.

## 5. Notation and computed parts

`Cleap/Tests/M195Tests.lean` compares `#logic_neg_confirm` with `#m176_before`, which leaves all evidence to Lean: the term, messages, statement, axioms and proof. They are the same in all cases.

| Case | Who reads the evidence |
| --- | --- |
| a `scoped` rule for lists, long lists, pairs, brackets, numbers, the minus sign, `⟨…⟩`, `.name …` or `.name`: before its namespace is opened, and after it is closed | the reader |
| the same nine rules inside their namespace, opened, or `local` | Lean |
| a `scoped` list that means its reverse, and `0x7` for 1: closed, opened, for one command with `open … in`, and closed again | the reader where closed, Lean where open |
| a second notation added for `[…, …, …]` or for `-…` | Lean |
| a `scoped` instance that makes 7 another number | the reader, which follows it |
| a computed part: first, in the middle, last, in each kind of place, in 33 and 41 lines, in wrong evidence, and under redefined notation | Lean |

A rule for one of these notations sends all evidence to Lean while it is in force, also where it doesn't apply. That costs time and no meaning.

## 6. Conditions

| | |
| --- | --- |
| 1. the same term, message, statement, axioms and proof | held |
| 2. step M176A's limits over 12 rounds | 1.03 together: held, 0.999. 100 ms for each median: **broken by 100 days**, +122 ms. The control breaks neither over 12 rounds, and breaks the second in each three |
| 3. the look takes at most 1% | held: at most 0.38% |
| 4. the kernel's check within 5% | held: 1.013, and 0.989 for the new requests |
| 5. the same for an editor, and the control differs | held |
| 6. waits at most 1.1 of those before | held: at most 0.81 |
| 7. medians over 100 ms slower are named | sections 2 and 3 |

## 7. First unmet obligation

**The kernel's check.** It is nearly all of what a long confirmation still takes, and nothing here makes it shorter.

## Commands

```
lake build Cleap.Tests.M195Tests
LAKE_ARTIFACT_CACHE=false scripts/m195/run.sh DIR    # about two hours, on a machine that does nothing else
python3 -B scripts/m195/summary.py                   # the tables, from the recorded runs
```
