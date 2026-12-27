# Step CA27P: numbers across several blocks (27 December)

Source: `doc/TASK-AGDA-CA27.md`, CA27P. Report `doc/reports/REPORT-CA27P.md`. Base `00ab5f02a4c3d27af90162ce1275743d0e35bfe4`, which has CA26D, CA26E and CA26F. New files only, under `agda/clients/CA27P/`, `agda/test/refused/CA27P/` and `agda/ca27p/`, and the step's own `agda/caf3/inventory/CA27P.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from a sibling study or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Rank and select across several disjoint successful blocks in request order | `Blocks.chosen`, `number-of` | `chosen-is`, `number-chosen`, `chosen-number`, `rows-are` |
| By summing counts conditional on each prefix | `Merge.pick`, `before`, `weight` | `pick-is`, `number-row`, `pick-right`, `shared` |
| Disjointness proved at the observation used, or the input rejected | `Apart`, of the requested rows; `checked` | `plan-apart`; `checked` returns its own evidence |
| Fuel fixed before conditioning | `Blocks.funded` | `through`, `same-successes`; `not-early` |
| Interleaving blocks | | `turns-rows`, `uneven-rows`; `run.py` |
| A projected collision | | `forgetful-found`, `apart-with-y`; `run.py`, engine `p` |
| A prefix that would save fuel if decided early | | `lopsided-rows`, `not-early`, `early-neighbour` |
| Comparison to CA25F | | `as-in-search`, `as-CA25F`; report, section 5 |
| Smallest negative control and a passing neighbour | `in-turn`, `decided-early`, `forgetful` | `not-in-turn`, `not-early`, `forgetful-found` and their neighbours |

## Audit of the roots

`CA27P.Merge`, `CA27P.Order`, `CA27P.Blocks`, `CA27P.Apart`, `CA27P.Exact` and `CA27P.Controls`, each at `clients/CA27P/<name>.agda`, are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`. `CA27P.Program` is executable support, though it needs no weaker option: it reads and prints text, and no theorem is about it. `ca27p/Main.agda` is the driver, with the study's only postulate, input and output. No module declares a primitive or binds a builtin. The files under `test/refused/CA27P/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**Recursion on the newest key, with the newer cells put aside in the label.** The keys are read oldest first, but a store is built with the newest outside. Turning the stores around would need an equation between numbers in the types. This way every definition follows the store.

**The numbering is defined for any blocks,** with one number for each block of a row. So its theorems need no disjointness. Disjointness then turns numbers of entries into numbers of rows.

**A split's bit is a condition on the request,** and not a decision. As a decision it would make draws free.

**The check returns evidence both ways,** and not a Boolean.

**CA25F's list of successes is the specification,** and not its program. So the comparison needs no coverage.

## Left open

Blocks that share the work of solving their common splits. A plan whose blocks are too many to list. The route of a row.
