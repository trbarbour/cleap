# Step M227: two guards that exclude a sum together, fixed before the run

Brief: `doc/TASK-LEAN-AFTER-1702.md`, M227 (PR 1763). Base: main ab819a02.

**The gap.** With `k ≤ a + 2b` and `k ≤ 2a + b`, 1 isn't a result of `a + b` for `k = 2`, but each guard alone allows it. In step M218's record seven requests of `crossed` like this have only a reason. `#m227_show` adds two rows of guards that the evidence names to one side of the value, where `#logic_neg_show (explaining)` has only a reason.

**Known before this was written.** The requests in `Cleap/Tests/M227Tests.lean` were asked. None of the drawn queries was asked.

## Requests

- **Step M218's 4,299**, among them the seven.
- **New, 972**: the nine queries of `M227Client`, with inputs 0 to 8 and the numbers 0 to 11.
- **Held out, 1,008**: twelve queries drawn by a fixed seed (`queries.py`), nine with two guards and three with three, with inputs 0 to 6 and the numbers 0 to 11. A guard has coefficients of 1 to 5 and is a lower or an upper limit.

## Expected

1. The seven are explained, and every other request of step M218 has the words recorded there.
2. Where all guards together exclude the value and everything on one side of it **also for fractions**, a request with evidence is explained. This is computed without Lean, from the corners of the area that the guards allow. For two unknowns two guards are always enough for that.
3. What is left needs whole numbers, or excludes the value and not all on one side. These are counted apart.

## Rules

- **Stop** and tell Tim if an explanation contradicts a result, or if a request that is explained today, or has no evidence, gets other words.
- **The judge** is step M184's, for a choice step M191's. Guards and results are written without Lean. All results are looked for, with all guards and with the named ones alone.
- **The evidence missing, or there twice**: nothing new may be said.
- Where more is true than is said, it is counted.
- The control: wrong explanations made from right ones, and how many the judge notices.

## Time

One process alone, five rounds in turn, medians: 30 of the newly explained requests, spread evenly, and 30 that are explained today. Each explanation over 100 ms is named, and each that is more than 100 ms slower than today's.

Step M227A removed `M227Explain`, which `Pairs.lean` imports. To ask the requests again as here, take commit c7ee9aa79. `scripts/m227a/check.py` asks the public command.
