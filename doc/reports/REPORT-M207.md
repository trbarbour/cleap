# Report M207: depth and editor behaviour of one computation

Task: `doc/TASK-LEAN-AFTER-1570.md`, M207. Measured on main cad34b50, with [step M203A](REPORT-M203A.md) and without step M206 (PR 1686). A study: nothing in the library changes. Tests: `Cleap/Tests/M207Tests.lean`. Trace: `doc/trace/M207.md`. Programs, rules and data: `scripts/m207`.

*The new check* is step M203's computation, unchanged. Since step M203A `#logic_neg_confirm` uses it, and so does `#m203_one`. *The check before* is the one until then, in `#m203_before`.

## 1. Result

- **The first depth failure is one line that adds up 1,022 rows.** 1,021 rows still pass at Lean's ordinary limit of 512 levels. `#logic_neg_confirm` accepts the 1,022 as well, because after such a stop it runs the check before.
- **The number of lines, the number of rows and the trees don't come near the limit**: at most 129 levels for 1,025 lines or 1,025 rows.
- **A second check after a stop at the heartbeat limit is useless.** The check before needs 1.4 to 3.1 times the heartbeats of the new one, for all 24 requests. The command is right not to try it there.
- **An editor shows the same as before and waits less.** With 13 exams the check after an edit takes 9.2 s instead of 39.3 s. Hover and definition are the same at all 2,256 places asked.
- **One of my claims was wrong**: I expected every large request to stay under 128 levels. 300 days need 152.

**Recommendation: no change to the command for depth.**

## 2. Depth

One thing grows at a time, and the rest stays small. Least recursion depth at which the kernel accepts:

| What grows | Size | Check before | New check | New check, trees 8 levels deeper |
| --- | ---: | ---: | ---: | ---: |
| lines | 65 | 9 | 9 | 9 |
| | 257 | 33 | 33 | 33 |
| | 1,025 | 129 | 129 | 129 |
| lines, each using the one before | 257 | 33 | 33 | 33 |
| rows of the request | 65 | 3 | 5 | 7 |
| | 1,025 | 3 | 6 | 8 |
| rows that one line adds up | 66 | 19 | 35 | 35 |
| | 258 | 67 | 131 | 131 |
| | **1,021** | 258 | **512** | 512 |
| | **1,022** | 258 | **513** | 513 |
| unknowns | 129 | 35 | 18 | 18 |

- **A long sum costs half a level for each row**, and a quarter in the check before. Lines cost an eighth each, in both. Unknowns cost an eighth, and a quarter before.
- **Capacity hardly matters.** I ran each size with trees of the least depth that holds everything, and of 1, 4 and 8 more. Eight more levels of tree add at most two levels of recursion to what the command needs. So do powers of two: below, at and above each of them the depth differs by at most one level.
- Sizes are 1 to 65, then 255 to 257 and, for lines and rows, 1,023 to 1,025, and 127 to 129 unknowns. Chains of 1,024 lines aren't measured: an attempt beside a build was stopped, and I left the size out.

**Step M203's six large requests**, which aren't made up of one thing:

| | 160 days | 220 days | 300 days | 11 exams | 12 exams | 13 exams |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| check before | 42 | 57 | 77 | 25 | 30 | 36 |
| new check | 82 | 112 | **152** | 25 | 30 | 36 |

The days have one line that adds up about as many rows as there are days. By the rule above such a request would reach 512 levels at about 1,000 days. That is a calculation, not a run.

## 3. A second check after a stop

`Fallback.lean` is a private copy of the command's check, which gives the check before its turn after **every** stop. The kernel doesn't show its count of heartbeats, so the program finds the least limit at which each check accepts, to an eighth.

| | New check alone | With a second check after every stop |
| --- | ---: | ---: |
| limit enough: accepted | 24 of 24 | 24 of 24 |
| half of that limit: stopped at the heartbeats | 24 of 24 | 24 of 24 |
| time for these 24 stops together | 3.6 s | **7.0 s** |
| wrong first number, no limit: refused | 24 of 24 | 24 of 24 |
| interrupted half way: interrupted | 24 of 24 | 24 of 24 |

- **The second check only doubles the time until the answer "stopped".**
- Within Lean's ordinary limit of 200 thousand heartbeats the new check accepts 8 of the 24 requests, and the check before 4.
- **No refusal and no interruption became an acceptance.** I also interrupted the copy during its second check: 23 of 24 ended as interrupted, and one had already stopped at the limit. `M207Tests` has the reason: the kernel's interruption is thrown as an exception before any code can ask for a second check.
- I made no stop at the **memory limit**, so nothing is claimed for it.

## 4. An editor

Step M195's program asks Lean's server at every place in the first and last line, and at 300 others. *Blind* is a control, a command that tells an editor nothing.

| | 100 days | 10 exams | 13 exams |
| --- | ---: | ---: | ---: |
| lines | 101 | 145 | 265 |
| places asked | 926 | 587 | 743 |
| **the same hover and definition, now and before** | **926** | **587** | **743** |
| the same hover, blind and before | 0 | 0 | 0 |
| wait for a hover, before / now, ms | 20 / 21 | 33 / 30 | 91 / 93 |
| **check after an edit, before / now, s** | 2.4 / **1.2** | 8.0 / **2.5** | 39.3 / **9.2** |
| the same, blind, s | 0.9 | 1.8 | 5.0 |
| memory of the file's process, before / now, MB | 229 / 230 | 236 / 231 | 459 / 443 |

- "Find references" is complete for `.guards`, `.sum`, `.div`, `.row` and `.line`, up to 949 uses. The messages are the same.
- Waits are medians, six for an edit, on a machine that did nothing else. I asked the server, and haven't looked at an editor's window.
- **What an editor shows is now a large part of the wait**: blind runs the same check, and with 13 exams it is 4.3 s faster.

**Scoped notation**: a list of three that means its reverse, and `0x7` for 1, each closed and opened. `#m203_one` and `#m203_before` leave the same messages, statement and axioms, and both follow the meaning in force. `M195Tests` has more cases, for the public command.

## 5. Claims

| | |
| --- | --- |
| 1. trees add at most one level for each level of a tree | held |
| 2. the first failure is a sum, between 1,021 and 1,022 rows | held |
| 3. the large requests stay under 128 | **failed**: 300 days need 152 |
| 4. a refusal stays one, and an interruption is thrown on | held |
| 5. the check before needs the higher heartbeat limit everywhere | held |
| 6. the same hover, definition, uses and messages, and the control differs | held |
| 7. after an edit the new check is faster | held |
| 8. both commands follow redefined notation | held |

I had seen the sizes to 65, the long sums and four of the 24 requests before I fixed the claims.

## 6. First unmet

For long evidence in an editor, the information for hovers: 4.3 of 9.2 s with 13 exams.

A sum could also be added up without nesting, as step M206 did for its lookup. That would move the first failure, and no request here needs it.
