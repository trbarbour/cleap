# Report: step REP19 (can the order of a finished branch's log change its solver label?)

24 December 2026 · Claude for Timothy Barbour · Brief [TASK-LEAN-PARALLEL-501, REP19](../TASK-LEAN-PARALLEL-501.md) · Trace [`doc/trace/REP19.md`](../trace/REP19.md) · Started from the round's baseline `fc30442` · Theorems [`REP19Solver`](../../Cleap/Bridge/REP19Solver.lean), [`REP19Label`](../../Cleap/Bridge/REP19Label.lean) · Controls [`Cleap/Tests/REP19Label.lean`](../../Cleap/Tests/REP19Label.lean)

## 1. Answer

**Yes, but only between "witnessed" and "unresolved", and only while the work limit is small.** The log `2x = 2, y ≤ 1` and its reverse have the same models. With 5 solver calls one is witnessed and the other unresolved (`order_matters`). The two orders are reached by the real search from two programs that differ only in the order of their guards. At that limit one round reports itself exhaustive and the other doesn't (`search_sees`).

**What the order can't change**, for equal maps:

* **Dropping.** At every limit both branches are dropped or neither is (`SameAtoms.dropped`).
* **The settled label.** A point that is found in one order at any limit is found in the other at every limit from a computable one on (`SameAtoms.found`).
* **Soundness.** Each point, read by names, satisfies the other log as well (`replay_checked`).

**If the maps differ too, dropping isn't safe either.** Two branches related by REP10's `SameBranch` can be dropped on one side and unresolved on the other *at every limit* (`dropped_or_not`). They are never dropped on one side and witnessed on the other (`never_opposed`).

The runtime is unchanged, and no change is proposed.

## 2. How the label is made

This is about `leafLabel` with `refSolverC intervalCloser r`, the solver of the default schedule. `r` is the radius and the credit is the number of solver calls.

1. **Representatives.** Each reference in the log is replaced by its representative in the map.
2. **Columns.** The table lists the log's references once each, followed by the unknowns that the map's entries lead to. So the log's order decides the columns' order. A repeated reference keeps its *last* place. The comment on `AtomLog.cols` says the first, which is wrong; I left it, since the library is outside this step.
3. **Rows.** First the map's equations and `0 ≤ x` for each column, then the log's atoms in the log's order.
4. **Work.** Each call either closes the store by two atoms that contradict each other on one column, or splits the first column that is still open, or tries a point.

**The order of the columns is the only cause.** With equal column tables the labels are equal at every limit, down to the point, whatever the order of the rows (`label_rows`). So the rows needn't be sorted. A canonical order of *columns* would remove the effect for equal maps.

## 3. The counterexample

Radius 1. The log is `2x = 2, y ≤ 1`. The solver doesn't read `2x = 2` as a bound, so it has to try values of `x`.

| Credit | Log as written (`x` first) | Reversed (`y` first) |
| --- | --- | --- |
| 0 | unresolved | unresolved |
| 4 | unresolved | unresolved, one call too few |
| 5 | **unresolved** | **witnessed**, `y = 0, x = 1` |
| 6 | **unresolved**, one call too few | **witnessed** |
| 7 | witnessed, `x = 1, y = 0` | witnessed |
| 50 and more | witnessed (proved) | witnessed (proved) |

The whole exploration takes 9 calls in the first order and 11 in the second. So the order that is cheaper overall finds its point later.

**Four things to keep apart:**

| Difference | Can the order cause it? | Evidence |
| --- | --- | --- |
| Printed vector for one point | yes: `[1, 0]` and `[0, 1]` above | `order_matters` |
| Another point at the same credit | yes: `x + y = 1` gives `x = 0` or `y = 0` | `other_point` |
| Label | witnessed or unresolved, at a small credit | `order_matters` |
| Cost | yes, to the first point and in total | `order_matters`, `spent` |
| Soundness | no | `replay_checked` |

**Points must be moved by names, not by position.** The vector `[0, 1]` of the reversed log fails on the log as written (`not_by_position`).

## 4. Why dropping is stable

The solver drops a store exactly when the credit isn't zero and two of its atoms bound one column to an empty interval (`dropped_iff`). More credit never helps, because splitting a column at its lower bound creates no new contradiction of this kind. Whether two atoms contradict each other in this way depends on what they mean, not on how the columns are numbered (`single_of_dot`, `Renames.crossing`).

A point is found, with enough credit, exactly when the store has a model with every column between `-r` and `r` (`found_settled`). For a valid branch this says that some valuation satisfies the branch and gives every number in its log a value of at most `r` (`inBox_iff`). That sentence mentions neither columns nor order. The credit that I prove sufficient is the library's `refFuel`. It isn't sharp: 50 against 7 in the example.

## 5. What a client may rely on

| Situation | Relation that is justified |
| --- | --- |
| Equal maps, atoms in another order, **one credit** | both dropped, or neither. Nothing more: witnessed and unresolved occur together in both directions, and so do two different points |
| Equal maps, credits from `enough` on | the same kind of label. The points may differ |
| Maps with the same models (`SameBranch`), any credits | never dropped against witnessed |
| Maps with the same models, credits from `enough` on | both witnessed, or neither. Dropped and unresolved may still differ |

Three consequences:

* **`exhaustive` and `undecided` aren't invariant** under reordering at one credit.
* **The number of candidates is invariant** under reordering, since dropping is. It isn't under a change of map (`search_drops`).
* An optimisation that reorders guards should be compared by these relations, not by equality of labels.

The first relation is exact in the sense that every remaining combination occurs in the tests. The premises are weak: `SameAtoms` asks nothing about keys, repetitions or validity.

## 6. Other controls

| Control | Result | Where |
| --- | --- | --- |
| Contradictory log | unresolved at credit 0, dropped from 1 on, in both orders | `contradiction` |
| A cycle of atoms `x < y < x` | unresolved in both orders at **every** credit: it has no model, but no two atoms contradict each other on one column | `cycle_unresolved` |
| A cycle of aliases | not a well-scoped map. Dropping is still the same for both orders | the example after `loop` |
| Duplicate keys | outside `SameBranch`. Lookups agree with a log that has only the first atom, but the solver reads both: dropped against witnessed | `repeated_key` |
| Unused unknown in the map | no column, no cost | `unused` |
| Unknown with the coefficient 0 in an atom | a column, and one more call | `unused` |
| Alias where both unknowns are zero | with `x` an alias of `y`, `x - y` cancels and `z ≤ -1` is refuted. With both zero on their own, it never is | `dropped_or_not` |
| Direction of an alias | the same log, but one map leads to one more column. The first point takes 8 calls or 17 | `direction` |

## 7. Limits

* **One solver.** The theorems are about `refSolverC intervalCloser r`, at every radius. Another closer could make dropping depend on the order.
* **Fixed names.** Renaming private unknowns isn't studied here.
* **Direction of an alias.** The example shows that it matters below the settled credit. Whether a mere change of direction can also change *dropping* is open. The example of section 6 changes more than the direction.
* **`enough` isn't a practical limit.** It grows exponentially with the number of columns, and the default schedule's early rounds are below it.

**No decision is needed from Tim.** If labels should ever be independent of the guards' order, sorting the columns is the change to consider. It would settle equal maps, but not maps that differ.

## 8. Trusted inputs and checks

Trusted: Lean's kernel. Sections 2, 4 and 5 rest on quantified proofs. The controls are finite examples that the kernel evaluates, apart from `settled`, `cycle_unresolved` and `dropped_or_not`, which hold at every credit named. The work figures are counted solver calls, not time. Axioms are at most `propext` and `Quot.sound`, pinned in the tests.

Lean 4.36.0, four cores, 24 December, on `fc30442` plus this step.

| Command | Outcome |
| --- | --- |
| `lake build --wfail` | passed, 1974 jobs |
| `lake test` | passed: 39,661 declarations, no violations; the two uses of `Classical.choice` are those already on the exception list |
| `lake exe coverage` | passed: 38,325 pairs in 821 modules |
| `lake exe inventory` | passed: 882 modules, no excepted edge |
| `check-owner-imports`, `check-source-deps`, `check-forbidden`, `check-guard-order`, `check-classical`, `check-compat`, `check-trace` in `scripts/` | passed |
| `python3 scripts/import-bounds.py`, `python3 scripts/gen-e3-company.py --check` | passed |
| `scripts/test-checks.sh a`, `b`, `c`, `d` | passed, all 28 files |

Left to CI: the self-tests of the integration scripts and `mypy`. This step doesn't change those scripts.
