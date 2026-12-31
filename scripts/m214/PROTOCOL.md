# Step M214: how much is excluded where the result of a query without a choice is a sum, fixed before the run

Brief: `doc/TASK-LEAN-AFTER-1570.md`, M214 (PR 1635). Base: main d9903a84.

**The gaps.** Of step M184's 2,145 requests, 572 are about a query without a choice, have evidence other than an absence rule, and get only a reason from `#logic_neg_show (explaining)`:

| Evidence | Requests | Reason today |
| --- | ---: | --- |
| `fibreCover` | 275 | goes over the numbers that give this one value |
| `outsideImage` | 50 | the same |
| `valueClash` | 16 | the result isn't one unknown |
| `valueGuard` | 11 | the same |
| `guardsCycle` | 209 | a cycle of guards |
| `guardsTree` with a cycle | 11 | the same |

The first four are about sums: 352. The cycles are about guards alone. Step M191 found that 66 of the 209 are one sum of guards, and its reader is used here, so they are counted too, but apart.

`#m214_show` reads the evidence as that of a query with one alternative, by the readers of steps M191 and M201. Where they can't read it, today's reason stays.

**Known before this was written.** Twelve requests were asked by hand: `double` 1 3 for 5, 8 and 4, and 4 3 for any; `pair` 1 3 for 5 and 2 3 for 1; `renamed` 1 3 for 5 and 8; `total` 1 5 for 1 and 7; `triple` 1 3 for 7; `thrice` 1 3 for 5. The table had no evidence about the last six.

## The requests

- **Step M184's 2,145**, among them the 572.
- **New, 702**: `M214Client`'s `double` (`x + x`), `pair` (`x + y`), `renamed` (`x` and another name for it), `total` (a name for `x + y`), `triple` (three unknowns) and `thrice` (`3x`). Nine inputs of 0 to 8 for each, by a fixed seed, with the numbers 0 to 11 and "any result".

## Rules

- **Stop** and tell Tim if an explanation contradicts a result, or if a request that is explained today, or has no evidence, gets other words.
- **The text is read back** by step M184's judge. The guards and results of the new queries are written by hand. Every result is looked for without Lean: with all guards, with the named ones alone, and farther away where nothing bounds an unknown. Each named guard is the query's, the cases cover every choice of numbers once, and each case is so.
- **The evidence missing, or there twice**: nothing new may be said.
- What still gets a reason is counted by the kind of evidence, and requests without evidence by the query.
- Where more is true than is said, it is counted. That isn't a failure.
- The control: wrong explanations made from right ones, and how many the judge notices.

## Time

`run.py time`, one process alone, five rounds in turn, medians: every fourteenth request with evidence and a reason today, and every fortieth of the new ones. Each explanation over 100 ms is named.
