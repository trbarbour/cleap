# Report: step LU14 (from an explanation to a repair)

2 January 2027 · brief: `doc/TASK-LEAN-AFTER-1702.md`, LU14 · base: main ab819a02, Lean 4.36.0 · trace: `doc/trace/LU14.md`

**There is a fifteen-minute exercise in which a reader goes from the reason for a "no" to the smallest change that repairs it.** It follows step LU13's page. **No person has tried it yet**, so all times and replies here are rehearsals by a script. No command, default or other guide changes.

## 1. What it teaches

[The page](../../scripts/lu14/REPAIR.md) · [The answers](../../scripts/lu14/ANSWERS.md)

| Query | Request | Why not | Proposed | Nearer, and refused |
| --- | --- | --- | --- | --- |
| `fruit`, at least 5 pieces | 3 pieces | one guard, `need ≤ apples + pears` | need 3 | need 4 |
| `bags`, 6 apples and 5 pears | 3 bags | both guards | 4 apples | 5 apples |
| `weight`, at least 5 kilos | 3 kilos | the table has no evidence | | |

- **One guard says how far it goes** ("no result is 3 or less"), and the reader learns that it says nothing about 4. Two guards that are needed together say it too, since step M227A.
- **The example of the review** is 2 apples, 2 pears and 1 bag. Needing only apples, or only pears, one bag does. Needing both it doesn't. A need of 0 switches a guard off, so one query is enough for the contrast, and the evidence names both guards.
- **The unsupported case** has one unknown twice in its result. `#logic_neg_show` is `unanswered` for 5 kilos and also for 3, which is a result. `#logic_neg_find` decides both, so the page can say why `unanswered` isn't a no.

## 2. Checks

| From a fresh clone, 4 processors, Ubuntu | Time |
| --- | --- |
| the page's build, 749 jobs, without a network | 5 min 29 s |
| all commands of the page and its answers, without a network | 1 min 7 s, 12 of 12 steps, 27 replies as printed |

- Lean was installed before. Reading, guessing and typing aren't in these times: **how long a person takes is unknown**, and fifteen minutes is a guess.
- On the same build all guides, desk sessions and exercises give their printed replies: **96 of 96 steps, 197 replies**.
- `session.py plans` confirms the numbers by trying all cases.

## 3. What is open

- **A first reader**, for this page or any earlier one. Notes go on step LU12's form, `scripts/lu12/FEEDBACK.md`, and from there into the readers' log, which holds only what people did.
- The tutorial and the first session don't point to this page, since the brief asks for a private exercise.

**Later (2 January 2027):** step M227A taught `#logic_neg_show (explaining)` how much two guards exclude together. Before, the page said that this stays open. Its section "Two guards are the reason" and the second answer follow the new reply.
