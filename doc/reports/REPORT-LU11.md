# Report: step LU11 (a first session on queries with two alternatives)

30 December 2026 · brief: `doc/TASK-LEAN-AFTER-1508.md`, LU11 · base: main 001d8780, Lean 4.36.0 · trace: `doc/trace/LU11.md`

**There is a fifteen-minute first session that needs no other.** The reader predicts five replies about boxes, an order and the desk, and checks proposed repairs by asking again. **No person has tried it yet.** No command or default changes, and the exercises of steps LU9 and LU10 aren't edited.

## 1. What it teaches

[The page](../../scripts/lu11/TOGETHER.md) · [The answers](../../scripts/lu11/ANSWERS.md)

| The reader predicts | The reply | What it teaches |
| --- | --- | --- |
| a repair for any result: 8 things in full boxes | `exactly 2 more is enough (10)`, `exactly 2 less is enough (6)` | |
| a repair for the result 3 | `size, for the result 3: exactly 10 more is enough (18)` | the nearest number depends on what is asked for |
| a proposal, asked again | 18 has a result 3. 10 is excluded | a repair is checked by entering it |
| an alternative that Lean can't read, 12 and 20 things | `has a result: 2, by alternative 1 of 2`, then `undecided` | a yes needs one way, a no needs both |
| a joint exclusion: 5 pieces, with 3 on the shelf and a factory lot from 7 | `5 is no result. This evidence says nothing about any other number` | the shelf excludes 5 and more, the factory 5 and less. 4 and 6 need their own questions |
| an open direction: 125 hours, 2870 euros | `exactly 1 less is enough (124)`, and 126 or more undecided | the two directions are separate. "Undecided" is about the search |

- **In the last one the reader knows better.** A plan for more hours would also cover 125, so more hours can't help. Lean's line doesn't use that argument, and the page says so.
- **The boxes and the desk are the shipped ones**, `Cleap/Bridge/M180Client.lean` and `scripts/lu9/CHOICE.md`. The page writes each query out, so the reader's files are whole.
- **The unreadable alternative** is an offer written with `match`. The reader rewrites it with one more number, and Lean reads it. That both mean the same is the reader's claim, and the answer key says so.

## 2. Checks

- **From a fresh checkout without a network.** A clone with no build products, in a process that can reach no other machine, built everything and ran all steps of the guides, the desk sessions and the four exercises: **66 of 66 steps, 142 replies**. Lean itself was installed before. This was Ubuntu. The NixOS trial of step LU8 wasn't repeated.
- The new page and its answers are 10 of the steps, with 20 replies. The page needs no other module than step LU8's checklist builds.
- `session.py plans` confirms the page's numbers by trying all cases, seven new facts among them.

## 3. Steps LU9 and LU10 on the same build

| Check | Result |
| --- | --- |
| the replies printed on both pages and in their answers | all as printed, in the run of section 2 |
| `scripts/lu9/sweep.py` | 188 requests, 0 wrong, each reply as before |
| `scripts/lu10/repairs.py` | 138 requests, 0 wrong, each reply as before |

**No expectation on the pages is stale.** Two sentences of `REPORT-LU10.md` are: it says that a repair is only given for a request for any result, and it counts 57 steps with 123 replies. Step M188A changed the command, and rewrote that section of the page, before this base. The report stays as the record of its own day.

## 4. What is open

**A first reader.** Entries go to `scripts/lu7/READERS.md`, which has none, and which names this session too.

**Later (2 January 2027):** since step M226A Lean reads a `match` on a number. So that one alternative stays open, the page now uses a function that calls itself, and every second box of 10 is free.
