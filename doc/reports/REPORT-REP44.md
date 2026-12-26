# Report: step REP44 (the count from the source alone)

26 December 2026 · Claude for Timothy Barbour · Brief [REP44](../TASK-LEAN-AFTER-692.md) · Base `cf83846a` · Lean 4.36.0 · New module `Cleap/Bridge/REP44Source.lean` · Tests `Cleap/Tests/REP44Count.lean` · Trace [REP44](../trace/REP44.md)

## 1. Answer

**Yes: the count now has premises about the source only.** For a program `r` of REP31's language, written without labels:

```text
r.settled = true  →  r.nodes ≤ budget  →
r.ways v = shares (r.world .top) (occurrences bit v (searchAt r.run (n + 1) budget).answers)
```

The left side counts the ways in which the source gives `v`. The right side adds up, over the answers `v`, the number of assignments that each one stands for.

* `r.settled` is a check on the text: the result is always read (REP31).
* `r.nodes` is a number computed from the text (REP36's bound, now without labels).
* `n + 1` is any positive fuel.

This is `Raw.count_source`. `Raw.count_here` takes the budget `r.nodes` itself, so only the check is left. Freshness comes from [REP35](REPORT-REP35.md). The former premise that the run wasn't cut comes from [REP36](REPORT-REP36.md).

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems.

## 2. The conversions

The brief asks to check every supply and every world. The joined theorem is proved for any place `ι` in the supply and any first label `k` (`Raw.count_from`), and the statement above is its case at the root with labels from 0.

| Object | Without labels | With labels | Link |
| --- | --- | --- | --- |
| Search term | `r.runFrom ι k` | `(r.alloc k).1.lift ι` | `runFrom_eq`, at every fuel and every supply passed in |
| World | `r.worldFrom ι k` | `(r.alloc k).1.world ι` | definition; `world_sizes`, `size_world` |
| Budget | `r.nodes` | `REP36.nodes (r.alloc k).1` | `nodes_alloc`, **the same for every `k`** |
| Ways, check | `r.ways`, `r.settled` | the same of the labelled text | REP35's `ways_erase`, `settled_erase` |

Three consequences:

* **Names, fuel and budget don't matter for the count** (`count_same`), if the fuel is positive and both budgets reach the bound.
* **The numbers of alternatives in the world are read off the text** (`world_sizes`), and the world has as many assignments as the source has results, failures included (`size_world`).
* **The world must have the names of the run.** With answers found at one place and the world of another, the sum is 18 where 3 is right (`wrong_world`). The types don't prevent this, since both worlds are lists of names. The theorem does, by using the same `ι` and `k` twice.

## 3. Examples

| Program | Bound | Nodes visited | Ways `true`, `false` |
| --- | ---: | ---: | ---: |
| Two coins differ (`apart`) | 7 | 7 | 2, 2 |
| A draw of three and an unknown bit differ (`tightS`) | 10 | 10 | 3, 3 |
| REP31's example with an alias (`looseS`) | 46 | 6 | 4, 2 |
| Two alternatives at the head | 18 | 18 | 24, 24 |
| The same two behind a match | 94 | 18 | 24, 24 |

In every row the sum over the answers equals the ways. For the first three this is also the general theorem at every positive fuel (`counts`).

**Without a condition the count can be wrong:**

* **Too few nodes.** With 6 of 7 nodes the search of `apart` loses one of the two ways of `false`. The run says that it was cut.
* **No fuel.** `tightS` has no answers. The budget is still enough, and the flag for fuel is set. `apart` has no unknown bit and gets the right count even so. So positive fuel is sufficient and not always needed.
* **A result that isn't read.** For `let x := free; x` the source has one way for each bit, and the sum gives 0 and 2. `settled` refuses this program.

## 4. Enough isn't least

`r.nodes ≤ budget` is sufficient, not necessary. `looseS` has the right count with 6 nodes, where the bound is 46 (`below_bound`), and is cut with 5. The two alternatives behind a match need 18, where the bound is 94.

So a budget below the bound says nothing by itself: the count may be right (`looseS` with 6) or wrong (`apart` with 6). Then the flag of the run decides, which is REP35's `count_ways`. **I propose no command default from this number.**

## 5. What isn't proved

* **Only this language**: closed programs over bits, without calls or recursion. REP40 has calls and isn't used here.
* **`settled` can refuse a program whose count would be right.** It is REP31's check on the text, unchanged. REP39 removes it by a last match and isn't used here.
* **One round of the search**, with the given budget.
* **Nothing about the generator.** `r.run` is the one-pass translation of REP35. For six generated queries REP35's tests prove that it is their translation.
* **Trusted:** Lean's kernel, and `Raw.outcomes` as the meaning of the source.

**Surprises:** none in the proof. The joining step needed no new idea about the search. The new part is that the bound can be computed before labels are given out.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,361 jobs), `lake build --no-build --wfail`, `lake test` (43,257 declarations audited), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP44Count
```

Both modules are registered as examples, by their own entry files. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed. The tests have no generated queries, so there are no new pin files.
