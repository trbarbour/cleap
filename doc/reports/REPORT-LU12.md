# Report: step LU12 (a reader's own first query)

31 December 2026 · brief: `doc/TASK-LEAN-AFTER-1570.md`, LU12 · base: main cc2962ce with the head of PR 1648 (step M197A, 2ec5d8dd) merged, so with steps M197A, M198A and M199A, Lean 4.36.0 · trace: `doc/trace/LU12.md`

**There is a twenty-minute session in which a reader writes a query of their own.** It starts from a file that works, and it says what to do when Lean can't help. **No person has tried it yet.** No command or default changes. Two replies in the exercises of steps LU10 and LU11 were out of date, and have other numbers now.

## 1. What it teaches

[The page](../../scripts/lu12/OWN.md) · [The file that works](../../scripts/lu12/Start.lean) · [The answers](../../scripts/lu12/ANSWERS.md) · [The feedback form](../../scripts/lu12/FEEDBACK.md)

| Asked for | On the page |
| --- | --- |
| a working LU11 example | the boxes, in a file with five numbered parts. Another query needs the same five |
| one name used twice | `add team team`: 8 players with 4 seats, and never 7. In the answers two names give 7 |
| a sum in a choice | two equal teams, or one team and the host |
| a requested value and a checked repair | 7 players: `exactly 2 more is enough (6)` |
| asking again | 6 seats work, 5 don't |
| no evidence in the table, a repair that isn't read | both are met on the way, and a table says what to try for five such replies |

The last exercise is a query about something of the reader's own. It has no answer key: the reader writes down one possible and one impossible result first.

## 2. Checks

- **From a fresh checkout without a network.** A clone with no build products, in a process that can reach no other machine, built everything and ran all steps of the guides, the desk sessions and the five exercises: **77 of 77 steps, 159 replies**. Lean itself was installed before. This was Ubuntu. The NixOS trial of step LU8 wasn't repeated.
- The new page and its answers are 10 of the steps, with 17 replies. They need no other module than step LU8's checklist builds.
- `session.py plans` confirms the page's numbers by trying all cases, five new facts among them.

## 3. Changes to earlier exercises

Step M199A lets Lean settle two requests that stood for an open answer. Step M198A's words are its own change.

| Page | Before | Now |
| --- | --- | --- |
| `scripts/lu10/FIX.md`, question 4 | 130 hours, 2870 euros: 125 to 127 open | 201 hours, 4345 euros: `201 less is enough (0)`, `at least 7 less is needed (194)`. Asked by itself, 194 works |
| `scripts/lu11/TOGETHER.md`, question 5 | 125 hours, 2870 euros: more hours open | 175 hours, 3765 euros: more hours settled, fewer open from 168 down. Asked by itself, 168 works |

In `FIX.md` the two open requests now differ in the end: seven hours less are needed in both, and are enough in only one. `scripts/lu10/repairs.py` asks the new request too: 140 requests, 0 wrong.

## 4. What is open

- **A first reader.** The short form is for people only. Entries go to `scripts/lu7/READERS.md`, which has none.
- **A natural first form isn't read.** `let team := (let n := free; …; n); add team team <|> .succ team` is declined by `#logic_neg_find`, although each alternative uses the name: `M202Front.needs` has no case for a choice. That a choice needs the name when both sides do follows from `needs_total` in four lines. The command wasn't tried with it. The owner of step M202A measures it with step M211. Changing the command is Tim's choice, and would change the section "A second way to play".

## 5. After step M211A (1 January 2027)

Tim chose that the command reads such a name also before a choice. So the page's second query is answered as it stands, and this was changed:

| Section | Now |
| --- | --- |
| "A second way to play", "Seven players" | one query, `evening`, without the rewritten `games` |
| "When Lean can't help" | a third way to play is a `match`, which Lean still doesn't read. Written as a rule with one more unknown, it is read, and repaired |

Sections 1 to 4 describe the page before this change. All 78 steps of `scripts/lu8/session.py` give their printed replies, and no other page needed a change.

**Later (2 January 2027):** since step M226A Lean reads a `match` on a number. So that Lean still can't read one way to play, the page now uses a function that calls itself: everybody brings a friend.
