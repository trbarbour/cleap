# Report: step CA38I (a restart between pages)

1 January 2027 · Claude for Timothy Barbour · Brief: CA38I in `doc/TASK-AGDA-CA38.md` (PR 1701) · Builds on [CA37T](REPORT-CA37T.md), unchanged · Trace [`doc/trace/CA38I.md`](../trace/CA38I.md) · Base `ee6f58ca95016c5ff6ebb078d4919f7ee78657e3` · Sources [`agda/clients/CA38I/`](../../agda/clients/CA38I), [`agda/test/refused/CA38I/`](../../agda/test/refused/CA38I), [`agda/ca38i/`](../../agda/ca38i)

A study. Tim's rule of 31 December stays: how rows are written doesn't change while searches are stored. Nothing here is offered for adoption.

## 1. Answer

**An interrupted command with many pages is the same as a shorter command that wasn't interrupted.** The first k lines are all the lines of the command with its first k calls and pages. So CA37T's theorem holds between any two lines, and no longer only between commands.

- **Any number of stops, at any lines:** the complete lines on the screen have the rows, in order, of one search that never stopped.
- **No text has to survive.** The last number on the screen and the layout are enough, with the query, the first limit and the old layout. A text is only one way to know the layout.
- **A mistyped number isn't safe.** That claim is refuted, by a proof and by 1,632 wrong numbers, of which 1,328 gave a wrong screen without any notice.

## 2. What the user must still have

| Evidence | Why | If it is wrong |
| --- | --- | --- |
| All complete lines, in order | They are the result | Nobody notices |
| The last number on the screen, or 0 if there is no page | It is the place | **Nobody notices,** see section 4. After the end: `no such number` |
| Any text of this search, **or** the layout of the screen | The layout of what follows | Another layout isn't noticed (CA37T, section 4) |
| The query and the first limit | They are the search | A text notices it. Without a text nobody does |
| The old layout, if the text is a bare one | A bare text doesn't name its layout | Nobody notices |

A last line that isn't complete has to be thrown away, its rows too. The text may be from any place of the search, also from one where it never stopped.

## 3. What is proved

For any queries with rows of two numbers, and any releases that are honest about texts without an envelope (CA37I's `Honest`). The calls and pages of a command may be any, and the command may also fail.

| Proved | Name |
| --- | --- |
| **The first k lines of a command are the lines of the command with its first k calls and pages,** in the same layout | `Through.cut-short`, `cut-layout` |
| A command that gives no text shows no row, no number and no status | `quiet` |
| **After an interrupted command, the state is that of a shorter history of CA36J,** and its number is the last one on the screen | `Between.interrupted`, `part-on-screen` |
| With the evidence of section 2 a restart always succeeds | `resumes` |
| **After any commands and any stops, the lines on the screen have the rows, in order, and the status of one search that never stopped** | `right`, `one-search` |
| Whoever has the text, the screen and the old layout can read those rows | `readable` |
| It isn't true that every number that a restart accepts leads to the right rows | `Controls.not-safe` |

**The shorter history** has the requests from before, and then those pages of the command that were seen. Its number is the last one of all complete lines. If only the line `there` was seen, or a page without rows, the place is the one that this line says.

The proof needs no new facts about searches. A command first decides how it is answered, and only then goes through its calls and pages, one line for each (`way`, `through`, `perform-is`).

## 4. Wrong numbers

Each number from 0 to 2 after the end, at each row of four searches, in place of the right one:

| The number is | Cases | What happens |
| --- | ---: | --- |
| Too small, with a row between | 969 | **Rows come twice.** Nothing is noticed |
| Too large, with a row between | 359 | **Rows are lost.** Nothing is noticed |
| Wrong, with no row between | 304 | The same rows |
| After the end | 20 | `no such number`, and nothing is shown |
| The right one | 10 | The rows of the search |

Each screen was as forecast: the rows seen so far, and then those of the search after the number given. **The number of a cut line is such a wrong number.** From `2,0 | 40 exhausted` a cut can leave `2,0 | 4`. All 15 of these gave a wrong screen.

## 5. Compiled, in separate processes

- **One command, cut after every character:** 126 commands with four pages, and 12,420 cuts, 11,538 of them inside a line. This leaves 882 different sets of complete lines, 399 of them after a page without rows and 252 before the first page was complete. Each was continued with four kinds of evidence: the text before the command, the text of 0, a text with a number that the search never reached, and no text at all. All 3,528 screens had the rows of an account that knows only the bounds, in order.
- **400 searches with many stops,** 1,410 processes and 1,382 outputs cut at any character. All screens were right.

Nine pages, bounds 20 and 20, target 60:

| Way | ms: median (range) | Allocated, MB | Largest live data, MB |
| --- | ---: | ---: | ---: |
| Nine pages in one command | 224 (194-263) | 403.5 | 0.61 |
| A page a process, each from the first text | 1280 (1169-1395) | 2284.3 | 0.61 |
| A page a process, each from the layout | 1262 (1184-1408) | 2283.8 | 0.61 |

**A stop costs the transitions up to it again,** as in CA36J. Which evidence is used makes no difference. Raw samples in [`raw.csv`](../../agda/ca38i/raw.csv). No bound on time is proved.

## 6. Limits

- **Lines are data in the proof.** That the user splits the output into complete lines, and reads the last number, is tested and not proved. CA38J studies it.
- One owner at a time, and one screen.
- Without a text, the program takes the user's word for the query and the first limit.
- Agda's compiler, GHC and the Python account are trusted for sections 4 and 5 only.

## 7. Checks

| Command | Result |
| --- | --- |
| The pinned Agda on the five modules and the three refused files | Accepted, and refused with the messages they state |
| `Controls` with one row changed, on a copy | Refused, so its computations are really checked |
| `nix-shell agda/toolchain.nix --run 'python3 agda/ca38i/run.py check'`, then `measure agda/ca38i` | As in sections 4 and 5, output in [`recorded.txt`](../../agda/ca38i/recorded.txt) and [`times.txt`](../../agda/ca38i/times.txt). By hand, not in CI |
| `mypy --strict agda/ca38i/run.py` | No issues |
| `agda/caf2/run.sh roots $(cat agda/ca38i/roots.txt)`, in two parts | Compatible core |
| `python3 agda/caf3/gate.py inventory --base ee6f58ca95016c5ff6ebb078d4919f7ee78657e3` | Passed |
| `scripts/check-trace.sh` | Passed |
| `agda/scripts/check.sh` with all parts | Not run locally. CI runs its parts on the PR |

No module declares a primitive or binds a builtin. There are no unresolved assumptions.
