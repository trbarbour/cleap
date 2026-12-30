# Report: step LU10 (fix the request, or change the input)

30 December 2026 · brief: `doc/TASK-LEAN-AFTER-1440.md`, LU10 · base: main 1fcd2479, Lean 4.36.0 · trace: `doc/trace/LU10.md`

**There is a twenty-minute session in which a reader predicts what Lean will say, and then fixes the request or changes the input.** Its 21 replies are printed as Lean gives them. **No person has tried it yet.** No command or default changes.

## 1. What it teaches

[The page](../../scripts/lu10/FIX.md) · [The answers](../../scripts/lu10/ANSWERS.md)

| The reader predicts | The reply | What it teaches |
| --- | --- | --- |
| a witness: 5 shifts of Ada's | `has a result: 5` | |
| an exclusion: 9 shifts | `no result is 9 or more` | the evidence is about the request. Asked for 7, it says "7 or more" |
| an exact repair: 500 euros | `exactly 10 more is enough (510)` | the nearest number, and nothing about 515 |
| a sufficient repair: 130 hours | `6 less is enough (124)`, `at least 3 less is needed (127)` | 125 to 127 stay open. One more question settles all three |
| an open answer: 160 hours | `at least 7 less is needed (153)`, the rest undecided | "needed" isn't "enough": 153 fails, 152 works |

- **One requested number and a change together.** `(changing := grant)` is only said for a request for any result, so asking for exactly 5 shifts or days gets no repair. The page makes the number an input, gets "250 more" and "350 less", and then **checks both grants on the first query**. It also says what stays unproved there: that nothing nearer works.
- **The small table** is Ada alone, for `#logic_neg_show (explaining)`.

If step M188 is adopted, which studies a repair for one requested value, that section has to change.

## 2. Checks

- `scripts/lu8/session.py run` has the new page too: 57 steps with 123 replies in all.
- **From a fresh checkout without a network.** A clone with no build products, in a process that can reach no other machine, built everything and ran all steps: **57 of 57 steps, 123 replies**. Lean itself was installed before. This was Ubuntu. The NixOS trial of step LU8 wasn't repeated, and the page needs no other module than step LU8's checklist builds.
- `session.py plans` confirms the page's numbers by trying all plans.
- `scripts/lu10/repairs.py` asks the desk 138 times how the hours or the grant have to change, where there is no plan, and compares each part of the line with all plans. **None is wrong.**

| The line | Requests |
| --- | --- |
| exact, in each direction that helps | 108 |
| no number helps | 15 |
| needed, and open whether enough | 13 |
| enough, and open whether a nearer one is too | 2 |

The kinds aren't shares of ordinary use: 40 of the 69 inputs were drawn from large grants, where searches stop. For grants the comparison goes up to 6,000 euros.

## 3. Guides

- One sentence each in `doc/GETTING-STARTED.md` and `doc/TUTORIAL.md`. The offline checklist names the new directory.
- `scripts/lu7/TRY.md`, question 5, said that Lean leaves Ada's 4 hours open. Since PR 1481 only the table does, and the question says so now.
- The changes for the tutorial that steps LU6 and LU7 prepared still apply.

## 4. What is open

**A first reader.** Entries go to `scripts/lu7/READERS.md`, which has none. It asks for the predictions now.
