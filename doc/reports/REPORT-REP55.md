# Report: step REP55 (the count of every program from its source, after a last demand)

26 December 2026 · Claude for Timothy Barbour · Brief [REP55](../TASK-LEAN-AFTER-754.md) · Base `ebae4568` · Lean 4.36.0 · New module `Cleap/Bridge/REP55Read.lean` · Tests `Cleap/Tests/REP55Open.lean` · Trace [REP55](../trace/REP55.md)

## 1. Answer

**After a last demand for the bit, the count needs no check on the program.** [REP44](REPORT-REP44.md) counts from the source, if the result is read. [REP39](REPORT-REP39.md) reads every result by `match r with | true => true | false => false`, here `r.read`. Together, for every program `r` of REP31's language without labels:

```text
r.nodes ≤ budget  →
r.ways v = shares (r.world .top) (occurrences bit v (searchAt r.read.run (n + 1) budget).answers)
```

This is `Raw.count_read`, for both values and every positive fuel. `Raw.count_read_from` has every place in the supply and every first label.

**The bound is that of the program before the change.** That is the surprise of this step. The demand makes the search longer, by two nodes for each answer that was open. But `r.nodes` always leaves room for them (`Raw.opens_nodes`).

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems.

## 2. Which bound

There are two candidates. REP44 applied to the changed program gives `r.read.nodes`. That is enough, and never better than `r.nodes` (`Raw.nodes_read`). It can be much worse, because [REP36](REPORT-REP36.md)'s bound adds up alternatives at the head of a program, and the match hides them.

| Program | `r.nodes` | `r.read.nodes` | Nodes before | Nodes after |
| --- | ---: | ---: | ---: | ---: |
| `let x := free; x` | 3 | 3 | 1 | 3 |
| Two of them as alternatives | 7 | 15 | 3 | 7 |
| `(x =:= y) &> x` (alias) | 7 | 7 | 2 | 4 |
| `let x := free; x <\|> true` | 7 | 7 | 3 | 5 |
| Two coins differ (read already) | 7 | 7 | 7 | 7 |

The first two rows are tight: with one node less the run is cut (`old_bound`).

**Why the old bound is enough.** A match on alternatives gives the same search term as alternatives of matches (`inner_run`). So the demand can be put at the ends of the program, where it adds no draw and leaves the bound as it was (`inner_nodes`).

**A budget that was only observed isn't enough.** Three nodes finish the second program, and after the change they don't (`old_run`).

## 3. What is preserved

* **The source's results**, their number and their order, failures included (`Raw.read_outcomes`). That holds if the result was unread too: an unknown bit that is returned has one way to `true` and one to `false`, before and after.
* **The draws**, so the world is the same (`Raw.read_world`).
* **Not the list of answers.** For `let x := free; x` one open answer becomes two answers with half the share each (`multiplicity`). The order can change as well (REP39).
* **If the result was read**, nothing changes (`read_before`; REP39's `Src.read_same`).

**Without changing the program** the same count comes from splitting each open answer in two afterwards (`Raw.count_halves`). It takes fewer nodes and has the same bound. A client that can see open answers should prefer it.

## 4. Broken uses

* **No fuel** (`no_fuel`). The demand needs a unit of fuel. Without it no way is counted, while the unchanged program still has its open answer.
* **Too few nodes** (`too_few`). With 6 of 7 nodes two of four ways are missing.
* **The wrong world** (`wrong_world`). With the answers of one place and the world of another, one way counts as two.
* **A reader that takes an open answer for `false`** gives 0 and 2 where 1 and 1 are right (`multiplicity`).

## 5. What isn't proved

* **The generator doesn't add this match**, and nothing here says that it follows the change.
* **Only this language**: closed programs over bits, without calls. One round of the search.
* **`r.nodes` is enough and need not be the least budget**, as in REP36.
* **Trusted:** Lean's kernel, and `Raw.outcomes` as the meaning of the source.

I propose no change to the library.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,467 jobs), `lake build --no-build --wfail`, `lake test` (43,257 declarations audited), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP55Open
```

Both modules are registered as examples, by their own entry files. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed. The tests have no generated queries, so there are no new pin files.
