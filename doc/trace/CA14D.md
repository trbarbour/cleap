# Step CA14D: two bounded draws of equal denomination (25 December)

Source: `doc/TASK-AGDA-AFTER-528.md`, CA14D. Report `doc/reports/REPORT-CA14D.md`. Started at `996a0f864889a10246d14cf66635b5794161bcb6`. New files under `agda/clients/CA14D/`, `agda/test/refused/CA14D/` and `agda/ca14d/`, and the step's own lines in `agda/caf3/inventory/CA14D.tsv`.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| From CA11H's draw charges and CA12D's reference | `Model.reference`: CA10F's `walk` twice and CA12D's `select` | Accepted; the draws of `run.py` |
| Private x + y = t with x ≤ b, y ≤ c | `Feasible`, `test` | `impossible`, `zero-bounds` |
| Feasible interval by increasing y | `between` from t − b to min(c, t); `every-right` | `only-last`, `only-first` |
| Price constant strictly inside | `interior` | `no-end-there` |
| The ends examined separately | `first-end`, `last-end`, `only-end` | `gap`, `nothing-to-pay` |
| A constant number of arithmetic operations | `procedure` as a value of `Steps`; `ten` | `refused/CA14D/NineOperations` |
| The count too | `counting`, `two`; `counted` | Counts compared in `run.py` |
| Empty, one, interval, separated ends | `Answer`, `Proper` | `refused/CA14D/AcrossTheGap`, `EndsAreNeighbours` |
| t = 0 and coincident ends not counted twice | `Proper`, `affordable-right` | `refused/CA14D/ZeroCountedTwice` |
| Equal to an independent bounded reference at every fuel, with order | `expansion`, `same-outcome` | 3,618 queries |
| The exhaustion rule for that tree | `reference-ends`, `ends-from`, `cut-below`, `needs-the-fuel` | `refused/CA14D/EmptyIsNotEnded` |
| b = c = t = 2 at fuels 2, 3, 4 | `gap`, `gap-shapes` | By `refl` |
| Asymmetric bounds, impossible totals, zero bounds | `only-last`, `only-first`, `impossible`, `impossible-cut`, `zero-bounds` | By `refl`; `impossible` in general |
| Failure of stopping at the first unaffordable point | `stops-early` | `refused/CA14D/StopsAtTheGap`; 91 queries |
| Operation counts against bit complexity | Report §3 | |
| No appeal to CA13D | None imported, and it isn't on this base | The imports |

## Modules

All under `agda/`, with `--safe --cubical-compatible` in the file and `--safe -W error` from the library file.

| Path | Class | Modules of ours reached, itself included | Reachable builtins (`Agda.Builtin.`) |
| --- | --- | --- | --- |
| `clients/CA14D/Model.agda`, `Solver.agda`, `Agreement.agda`, `Controls.agda` | Verified core | 29, 30, 31, 32 | Bool, Char, Equality, Float, Int, List, Maybe, Nat, Reflection, Sigma, String, Unit, Word; `Agda.Primitive` |
| `clients/CA14D/Program.agda` | Executable support | 35 | The same 14. No `Strict` |
| `ca14d/Main.agda` | Excluded: input and output, one postulate, no `--safe` | | Those and IO |
| `test/refused/CA14D/*.agda` | Excluded: six files that must be refused | | |

## Decisions, and what was rejected

**The procedure is a value of a type of programs.** The alternative is a function with a second version that counts, and a proof that the two agree. Here one text is executed and bounded, and `Meets` lets the proof of correctness follow its questions. The price is that the procedure is written with continuations.

**Four shapes, with one way to write each set.** A pair of intervals would also hold every case, but then t = 0 and t = 1 have several forms and a count has to look for overlap. With `Proper`, two payments side by side are always an interval, and separated ends have a gap.

**Members and order, instead of induction on the bounds.** Two lists by strictly falling x with the same members are equal. The affordable set can go from two ends to an interval as the fuel grows by one, so an induction that follows the answer would have to take that jump apart.

**The price with t added.** The price alone needs b + c − t, which is a true difference only for feasible payments.

**If this were designed afresh today** (Architecture §9): the same, with `walk` in a module of its own, so that a model of draws wouldn't reach the generator.

## Left open

A generated query with x + y = t, and more than two draws.
