# Report M185: where the evidence reader stops

Brief: `doc/TASK-LEAN-AFTER-1379.md`, M185. Rules fixed before the counted run: `scripts/m185/PROTOCOL.md`. A trial came first, and the protocol says what it had shown.
Base: main 792233c3 (#1437). Study only: no reader, command, default or rule changes. PR 1438, which puts the reader into `#logic_neg_confirm`, was neither built nor timed here.

## Result

`written% w` gives **Lean's own term** in all the ordinary cases of the brief: at 16 and 17 brackets, 32 and 33 entries, `-0`, numbers of up to 3,000 digits, local instances, and computed entries in any place. The theorems of `#logic_neg_confirm` have the same statement, axioms and messages.

There are two differences. **Both are about the `written%` of this base.** After hearing of them, PR 1438's thread told me that its next version closes both, for the command and for `written%`; I haven't seen or tried it.

1. **Notation that a client gives another meaning.** Where a `macro_rules` changes `[…]` or `(…, …)`, Lean's term follows it and the reader's doesn't. The kernel checks whichever term it gets, so no theorem is wrong, but evidence can be accepted one way and refused the other.
2. **The editor shows less.** Over evidence that was read there are no types, "go to definition" leads to the reader itself, and "find references" misses the uses.

Giving up late costs 2 to 3% of Lean's own time, 2 ms in the largest case that could be told from the scatter. The one loss of more than 100 ms is a number of 20,000 digits, 240 to 474 ms.

## 1. Terms

`Cleap/Tests/M185Tests.lean` elaborates each text both ways and compares the terms, and how they are displayed. It uses `written%` and none of the reader's functions, so it also holds for another reader behind that name.

| Edge | Texts | Result |
| --- | --- | --- |
| 1, 16 and 17 pairs of brackets around five kinds of part; one pair where the reader allows none | 20 | the same |
| lists of 31 to 34 numbers, parts, lines, and all three, written out and with the last entry computed | 32 | the same; parts bound by `let` from 33 on |
| `-0`, `(-0)`, `-(0)`, `0x0`, `1_000`, `- 1` and others, as entry, constant and multiplier | 17 | the same; `-0` stays another term than `0` |
| numbers of 20 to 3,000 digits in every place | 16 | the same |
| computed entries, first, in the middle and last, and in each other place | 25 | the same |
| local instances for a number and for the minus sign, also with a computed entry | 2 | the same |
| instances that are variables, in a list of 33 | 1 | the same |
| no instance for the last number | 1 | the same message |

**Notation with another meaning.** With a local `macro_rules` that turns `[x, y]` into `[y, x, 5]`, the evidence `[0, 1]` is `[1, 0, 5]` to Lean and `[0, 1]` to `written%`. The same holds for pairs. The reader recognises the notation and builds what Lean defines it to be.
A changed minus sign is followed by both, because the reader has Lean elaborate each number. I know of no client that does such a thing. `scripts/m185/Notation.lean` records it, outside the build. The tests ask only for what has to hold of any reader: its result is refused as Lean's reading is, or it is the theorem about the request.

## 2. Proof scope

`#logic_neg_confirm` was given the same evidence both ways, for a request with no result:

- **Accepted** eight times, with the same statement and axioms (`propext`, `Quot.sound`): as it is, with 17 brackets, `-0`, a computed number, numbers of 40 digits, 33 and 41 lines, and an instance that gives 1 in another way.
- **Refused** three times with the same words, and nothing left behind: a wrong number in 17 brackets, a wrong line 32, and an instance that makes 1 another number.
- **Under changed notation** Lean's reading is refused and that of `written%` accepted. The statement doesn't mention the evidence. It is the theorem about the request, and the kernel has checked the proof.

## 3. Time

Elaboration of the evidence alone, medians of five rounds in ms (`scripts/m185/edges.tsv`):

| Evidence | written out: Lean | `written%` | last word computed: Lean | `written%` |
| --- | --- | --- | --- | --- |
| a row of 32 | 4.8 | 0.9 | 5.4 | 5.5 |
| a row of 90 | 18 | 1.4 | 19 | 19 |
| a row of 200 | 41 | 2.3 | 41 | 42 |
| 32 lines of 30 | 131 | 4.8 | 133 | 136 |
| 91 lines of 30 | 426 | 13 | 717 | 699 |
| 91 lines of 90 | 3,696 | 48 | 3,506 | 3,197 |

- **A late fallback** costs 2 to 3% on the four smaller shapes, and less than the scatter on the two largest (single runs of the last took 2.5 to 4.5 s). In the sum `written%` isn't slower. The reader has only looked at the syntax when it gives up.
- **A late failure**, with no instance for the last number: 106 ms for the three rows together with Lean, 101 with `written%`. Its numbers were elaborated for nothing, but each value only once.
- **Large numbers** are the reverse of the usual gain. Named, being over 100 ms: 20,000 digits, 240 to 474 ms. At 10,000 digits it is 72 to 138 ms, at 3,000 it is 12 to 19, and at 309 `written%` is faster. The time doubles, which fits the digits being turned into a number twice: once when the reader looks at them, and again when Lean elaborates the number built from it.
  I haven't profiled it. The fast finder stays far below such numbers.

## 4. The editor

`scripts/m185/editor.py` opens `Editor.lean` in `lean --server` and asks as an editor does. All answers are in `scripts/m185/editor.json`.

| Asked at | Lean, or `written%` that left it to Lean | `written%` that has read it |
| --- | --- | --- |
| hover over `2000`, `-4`, `7` | `2000 : Nat`, `4 : Int`, `7 : Int` | the general help for the notation around it, no type |
| hover over `.div`, `.row`, `.line`, `.guards` | the constructor with its type | the same general help |
| "go to definition", any token | `M23Round.lean`, `M19Cert.lean` or Lean's own files | `M176Read.lean`, the reader |
| "find references" of `Rule.div` | found | not found |
| a mistake, `.dib` | the error, and types elsewhere | the same, since it is left to Lean |

So the information is missing only from evidence that is written out and right in its form. The command of PR 1438 uses the same reader, so I expected the same there at 450c3a06, but haven't tried it. Its thread has these results, and says that its next version gives the editor the same answers as before.

## 5. Conditions

1. Nothing to stop for: no theorem, statement or axiom differs.
2. Met: the terms differ only under changed notation.
3. Met in the sums; the one median over 100 ms slower is named.
4. Recorded.

## 6. First unmet obligation

**Types under the mouse for evidence that was read.** This is a change to the reader, which PR 1438's thread owns. It has announced it for its next version. What it costs for the 8,000 numbers of a long table isn't measured here.

## Commands

```
lake build Cleap.Tests.M185Tests
scripts/m185/run.sh        # a minute and a half, on a machine that does nothing else
```
