# Report: step LU13 (enough, or the nearest)

1 January 2027 · brief: `doc/TASK-LEAN-AFTER-1635.md`, LU13 · base: main b89a8f2a, Lean 4.36.0 · trace: `doc/trace/LU13.md`

**There is a ten-minute exercise in which a proposed change works and still isn't the nearest.** It follows step LU12's page. **No person has tried it yet**, so all times and replies here are rehearsals by a script. No command, default or other guide changes.

## 1. What it teaches

[The page](../../scripts/lu13/NEAREST.md) · [The answers](../../scripts/lu13/ANSWERS.md)

Two teams play, or three teams of which one person is the referee. The second way is a `match`, which Lean doesn't read. There are 4 seats to a bench.

| Players | Lean proposes | Open | The nearest |
| --- | --- | --- | --- |
| 14 | `3 more is enough (7)` | 5 and 6 | **5**, with three teams |
| 16 | `4 more is enough (8)` | 5 to 7 | **8**: three teams never give 16 |

- **The two replies look alike**, and only one proposal is the nearest. So the reader can't guess it from the line, and learns to look for "exactly".
- **The proposal is entered again**, and 7 has a result. The closer 5 is entered too, and stays undecided.
- **The closer number is checked without that query**: first with a pencil, then with the readable control `ruled`, where the `match` is a rule. It says `exactly 1 more is enough (5)`, and for 16 `exactly 4 more is enough (8)`.
- That `ruled` means the same as `games` isn't proved. The page says so.

## 2. Checks

| From a fresh clone, 4 processors, Ubuntu | Time |
| --- | --- |
| clone | 6 s |
| the page's build, 747 jobs, without a network | 5 min 51 s |
| all commands of the page and its answers, without a network | 23 s, 6 of 6 steps, 10 replies as printed |

- Lean was installed before. Reading, guessing and typing aren't in these times: **how long a person takes is unknown**, and ten minutes is a guess.
- On the same build all guides, desk sessions and exercises give their printed replies: **84 of 84 steps, 170 replies**.
- `session.py plans` confirms the numbers by trying all cases.

## 3. What is open

**A first reader**, for this page or any earlier one. Notes go on step LU12's form, `scripts/lu12/FEEDBACK.md`. The tutorial and the first session don't point to this page, since the brief asks for a private extension.

**Later (2 January 2027):** since step M226A Lean reads a `match` on a number. So that the second way stays open, the page now uses a function that calls itself, with the same replies as before.
