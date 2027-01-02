# Report: step REP224 (counting a pair that is drawn whole)

2 January 2027 · Claude for Timothy Barbour · Brief REP224 of the work packages after #1702 (`TASK-LEAN-AFTER-1702.md`, #1763) · Base `ab819a023895d5cc5451345a831ba019b23b910b` (`main` with #1761), which has [REP201](REPORT-REP201.md) and [REP211](REPORT-REP211.md) · Lean 4.36.0 · Module `Cleap/Bridge/REP224Drawn.lean` · Test `Cleap/Tests/REP224Client.lean`, with the queries in `REP224Queries.lean` · Trace [REP224](../trace/REP224.md)

## 1. Answer

**The paths of `pairUnknown` can be counted**, with an unknown number and an unknown bit. Each of its steps draws a pair and gives it to `branch`, which opens it.

| Number | Assignments | `true` | `false` | Failed |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 2 | 1 | 1 | 0 |
| 1 | 8 | 1 | 1 | 6 |
| 2 | 32 | 1 | 1 | 30 |

One search finds these, nothing is open, and a theorem says that they are exact (`exact`). For every number, fuel and budget the counts are bounds (`bounds`). The text and its agreement with the generated query both come from the definition (`unknown_query`).

**Axioms.** `propext` and `Quot.sound` at most, pinned. The generator is unchanged.

## 2. The path rules

* **Drawing a pair decides nothing** (`draw_rule`). The body goes on with the unknown, and one label is used.
* **The first match on it asks for it** (`split_first`). This is one decision with one possible outcome, and it costs a unit of fuel.
* **A later match asks for nothing** (`split_again`). It finds the decision on the path and goes on with the same two components. So the pair is shared.

The components are unknown bits of their own. They are places in the pair, `arg 0` and `arg 1`, so their number isn't the number of draws.

## 3. How the counts work

Steps REP201 and REP210 count for draws of one bit. Here an assignment has a bit for each component, and every assignment opens every pair.

`Frame` says what the counts need to know of a program: the decisions that all assignments share, the unknowns that are bits, and the meaning for each choice of these. The theorems on the counts are about frames and name neither numbers nor pairs. For `pairUnknown` and the number `d`, the shared decisions are the constructors of `d` and those of its pairs. This works for pairs in pairs too.

## 4. Unused, shared and independent pairs

Each row is exact, and the same as by going through all assignments.

| Definition | Number | `true` | `false` | Failed |
| --- | ---: | ---: | ---: | ---: |
| `onlyFirst`, which uses one component | 2 | 4 | 4 | 24 |
| `idlePair`, which never opens its pair | 2 | 16 | 16 | 96 |
| `clashing`, the same component as `true` and as `false` | 2 | 0 | 0 | 32 |
| `twoPairs`, the same with two pairs | 1 | 4 | 4 | 24 |
| `nestedPair`, a pair in a pair | 1 | 4 | 4 | 8 |

* **What isn't used is left open.** `onlyFirst` has 2 solutions for the number 1 on one path.
* **Two projections of one pair share it.** `clashing` has no answer above 0, and from two pairs there is one. On each failed path of `clashing` the first pair is opened at most once.

## 5. Each fuel short

For the number 2, which needs three constructors, three units for the matches and one for the answer:

| Fuel | `true` | `false` | Failed | Cut |
| --- | ---: | ---: | ---: | ---: |
| enough | 1 | 1 | 30 | 0 |
| matches one short | 0 | 0 | 16 | 16 |
| matches two short | 0 | 0 | 0 | 32 |
| constructors one short | 0 | 0 | 30 | 2 |
| match on the answer one short | 0 | 0 | 30 | 2 |

What is missing is cut, and never a wrong answer. `enough` says that this suffices for every number: one constructor more than it has, three units and one.

## 6. Wrong labels

* **The pair and the bit exchanged** (`swapped`). By the text of `idleLast`, no path of `idlePair` belongs to the number 1. Nothing is open, and all 16 assignments are missing. The same happens if the caller exchanges its number and its bit.
* **The number's own unknown as the bit** (`own_bit`). The computed premise refuses it, and the counts are wrong: 0, 4 and 4 for 1, 1 and 6.
* **Equal counts don't show that a text is right** (`same_counts`). `onlyLast` reads the other component, and its counts are those of `onlyFirst`. Only the proof of agreement tells them apart. So no count here is used without one.

## 7. What is open

**First unmet obligation:** a match on the pair in the recursive definition itself, which has no text yet. The brief leaves it out.

The counts of steps REP201 and REP223 are for bits and could be frames too. I propose that only if a third kind of draw comes. There is no change to the library and no decision for Tim.

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail` (4,572 jobs), `lake build --no-build --wfail`, `lake test` (125,295 declarations), coverage, inventory and the check scripts. The test takes 6 s and 2.0 GB, mostly imports, and no proof of it takes 3 s. The weekly job's second kernel isn't installed here, so I haven't measured it.

```sh
lake build Cleap.Tests.REP224Client
```

The modules are registered as examples, by their own entry files. No library module, command, setting or CI file changed.
