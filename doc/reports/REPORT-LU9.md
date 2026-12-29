# Report: step LU9 (an exercise with a choice)

29 December 2026 · brief: `doc/TASK-LEAN-AFTER-1379.md`, LU9 · base: main 792233c3, Lean 4.36.0 · trace: `doc/trace/LU9.md`

**There is a fifteen-minute exercise on queries with a choice**, with a separate answer key. Its 20 replies are printed as Lean gives them. **No person has tried it yet.** No command or default changes.

## 1. What it teaches

[The page](../../scripts/lu9/CHOICE.md) · [The answers](../../scripts/lu9/ANSWERS.md)

A desk has to be covered for some hours, and a grant has to be spent to the last euro, by own people or by an agency.

| Grant, for 20 hours | Reply | What a reader can learn |
| --- | --- | --- |
| 1000 | a plan, by alternative 2 | one alternative is enough, and nothing is said about the other |
| 390 | none, for the same reason twice | "no result" needs a reason for each alternative |
| 500 | none, for two different reasons | own people can't spend it exactly, the agency covers too few hours |
| 3435 | alternative 1 open, alternative 2 has none, and then the table finds a plan **in alternative 1** | open isn't no |
| 4110 (answers) | alternative 1 open, and the table stops too | ask for more hours: at 180 the search finds a plan, which covers 20 as well |

- **Asking the displayed value back.** For 1000 euros the reply was 4. Asked for exactly 4, Lean falls back on the query's table, which confirms it. Asked for 5, the table has no answer, although 5 is impossible. The page says to write the number as a rule before the choice. Then both are settled.
- **The grouping warning.** Without the outer brackets Lean warns, and 390 euros get a "plan" in which nobody comes.
- **Eight and nine alternatives.** With eight the search answers, a yes and a no. With nine the table is asked at once, and settles both too.

If step M179 is adopted, the section "Ask the number back" has to change.

## 2. Checks

- `scripts/lu8/session.py run`, which runs every block of the guides, both desk sessions and both exercises: **44 of 44 steps, 98 replies**. It has one new thing: `<!-- refused -->` before a block says that Lean marks a reply there as an error, as at 4110 euros. The step then has to fail.
- `session.py plans` confirms the numbers of the page by trying all plans.
- `scripts/lu9/sweep.py` asks the page's query at 188 inputs and compares each reply with all ways to spend the grant. **None is wrong.**

| Reply | Requests |
| --- | --- |
| a plan | 82 |
| no result | 96 |
| an alternative open, and a plan from the table | 6 |
| open | 4 |

All four open requests are for 4110 euros, and each has a plan.

**How the numbers were chosen.** With 92 and 129 euros for a shift, 48 of 82 tried grants stayed open, and that isn't a good first example. With 95 and 130 almost all small grants are settled, and open ones begin near 3000.

## 3. Guides and offline use

- One sentence in `doc/GETTING-STARTED.md` and one in `doc/TUTORIAL.md` point to the exercise.
- The exercise needs no module that the guides don't build already, so step LU8's checklist holds as it is, and now names the new directory. With a finished build, all nine steps gave the same 20 replies in a process without a network. This was tried on Ubuntu, not again on NixOS.
- The changes for the tutorial that steps LU6 and LU7 prepared still apply.

## 4. What is open

- **A first reader.** Entries go to `scripts/lu7/READERS.md`, which has none.
- One requested number of a query with a choice takes about five seconds, and its answer depends on the table (step M179).
