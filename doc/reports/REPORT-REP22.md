# Report: step REP22 (can the direction of an alias change whether a branch is dropped?)

25 December 2026 · Claude for Timothy Barbour · Brief [TASK-LEAN-AFTER-526, REP22](../TASK-LEAN-AFTER-526.md) · Trace [`doc/trace/REP22.md`](../trace/REP22.md) · Started from the recorded main `699aec04`, which contains PR 532 · Theorems [`REP22Alias`](../../Cleap/Bridge/REP22Alias.lean), [`REP22Drop`](../../Cleap/Bridge/REP22Drop.lean), [`REP22Search`](../../Cleap/Bridge/REP22Search.lean) · Controls [`Cleap/Tests/REP22Alias.lean`](../../Cleap/Tests/REP22Alias.lean)

## 1. Answer

**No.** Whether an equation is recorded as "x is y" or as "y is x" never decides whether a finished branch is dropped. This is proved for every radius and every credit, on the interval closer that the default schedule uses. It answers the question that REP19 left open (section 7 of its report).

**It holds for whole rounds too.** Take a program of `N.L` and turn some of the aliases in its guards. The search then gives as many candidates, refuses as many alternatives and visits as many nodes, and it reports the same cuts by the budget and by narrowing (`search_turned`).

**What can still change is the label of a branch that is kept.** In REP19's example a point is found after 8 solver calls in one direction and after 17 in the other. In between, one branch is witnessed and the other unresolved (`credit`), so a round may call itself exhaustive in one direction only (`ask_label`).

**The guards' order is another matter.** The bindings `x = y, x = 0, y = 0` in this order give a branch that the first solver call drops. With `x = y` last, the branch is kept at every credit (`order_drops`). The two maps have the same models.

The runtime is unchanged, and no change is proposed.

## 2. The hypothesis

`Known D E` says that `E` records every entry of `D`:

* if `D` has "x is y", then `x` and `y` have the same representative in `E`;
* if `D` has "x is built by this constructor", then `x` has the same decision in `E`.

Two maps are **twins** (`Twin`) if both are well-scoped and each records the other. Direction plays no part in it. The relation can be computed, and the tests let the kernel decide it.

| Relation between the maps | Same models | Dropped together |
| --- | --- | --- |
| Twins | yes (`Twin.same`) | **yes** (`dropped_twin`) |
| Same models only | yes | **no** (`not_twins`, `order_drops`) |

What twins add to equal models is this: two unknowns that are equal only because both have the same decisions count as different from two that are joined.

**This can't be relaxed for joined numbers.** If `x` and `y` are joined in one map but not in the other, one atom tells the maps apart: `2x - y ≤ -1` is dropped by the first call where they are joined, and at no credit where they aren't (`separates`). This needs the first branch to be valid, and nothing about the second.

## 3. Why it holds

1. The solver drops a store exactly when the credit isn't zero and two of its atoms bound one column to an empty interval (REP19).
2. **One of these two atoms always comes from the log** (`crossing_log`). All one-column rows that a map gives hold at zero, so they can't contradict each other.
3. The log's atoms are read over representatives. If `E` records what `D` does, then each class of names in `D` lies inside one class of `E`, so a contradiction on one column stays a contradiction on one column (`crossing_known`).

So the proof gives more than the brief asks: **a branch that is dropped stays dropped when its map or log grows** (`dropped_extends`, for a valid larger branch). Turning an alias is the case where each side records the other.

For programs, adding the same bindings with some aliases turned gives twins again, or is refused on both sides (`Twin.turned`). When both unknowns are already decided, the equation passes to their arguments and may be recorded there in either direction. The proof covers this.

## 4. The exact stores

| Branch | Columns | Rows | Label |
| --- | --- | --- | --- |
| `x is y`, log `2x - y ≤ -1` | `y` | `0 ≤ y`, `y ≤ -1` | dropped from credit 1 on |
| `y is x`, same log | `x` | `0 ≤ x`, `x ≤ -1` | dropped from credit 1 on |
| `x = c + 1`, `y is c`, log `x ≤ 1` | `x, c` | `0 ≤ x`, `x = c + 1`, `0 ≤ c`, `x ≤ 1` | witnessed at 8 |
| `x = c + 1`, `c is y`, same log | `x, c, y` | the same, with `c = y` and `0 ≤ y` | unresolved at 8, witnessed at 17 |

The first pair has equal stores up to the name of the column (`stores`). In the second pair the direction decides whether the table has a third column (`extra_column`). That costs work, but its rows can't make a contradiction.

## 5. Controls

| Control | Result | Where |
| --- | --- | --- |
| The same log without the equation | never dropped | the example after `dropped_both` |
| Broader change of the map, REP19's pair | same models, recorded one way only | `not_twins` |
| The same guards in another order | dropped against kept, at every credit from 1 on. The search returns no candidate or one | `order_drops`, `order_search` |
| The same guards with the equation turned | no difference | `turned_search` |
| Equation between two successors | recorded one place down, twins again | `merge` |
| Turned program, by the general theorem | as many candidates at every radius, credit and budget; the label differs at credit 8 | `ask_same`, `ask_label` |
| A cycle of aliases | not well-scoped, so it has no twin | the example under "Outside the premises" |

## 6. Limits

* **One solver.** The theorems are about `refSolverC intervalCloser r`. A closer that combines rows could drop more, and would need its own argument.
* **One search.** The branch theorems hold for any branch that is valid in the sense of the library (`Branch.Valid`). The search theorem covers good, typed programs of `N.L`, not `Bool`, lists or pairs.
* **Only the direction is free in the search theorem.** The order of the guards and the names of the equation stay fixed.
* **Labels of kept candidates** aren't compared for programs. For two finished twin branches with one log, `same_twin` gives REP10's `SameBranch`, so REP19's results on settled labels apply.
* **For decided unknowns** I haven't shown that the hypothesis is the weakest possible. `separates` treats numbers that are joined on one side only.

**No decision is needed from Tim.** If dropping should ever be independent of the guards' order, the map would have to join two unknowns that are decided alike, or the closer would have to use such decisions.

## 7. Trusted inputs and checks

Trusted: Lean's kernel. Sections 1 to 3 rest on quantified proofs. The labels at the credits named in sections 4 and 5 are finite examples that the kernel evaluates, apart from those said to hold at every credit, which are proved. Credits are counted solver calls, not time. No sampling and no conjecture is used. Axioms are at most `propext` and `Quot.sound`, pinned in the tests.

Effective settings: Lean 4.36.0 and the options of `lakefile.toml` (`autoImplicit` and `relaxedAutoImplicit` off, `backward.match.sparseCases` off). The new files set no option. Four cores, 25 December, on `699aec04` plus this step.

| Command | Outcome |
| --- | --- |
| `lake build --wfail` | passed, 2100 jobs |
| `lake test` | passed: 40,876 declarations, no violations; the two uses of `Classical.choice` are those already on the exception list |
| `lake exe coverage` | passed: 41,676 pairs in 884 modules |
| `lake exe inventory` | passed: 945 modules, no excepted edge |
| `check-owner-imports`, `check-source-deps`, `check-forbidden`, `check-guard-order`, `check-classical`, `check-compat`, `check-trace` in `scripts/` | passed |
| `python3 scripts/import-bounds.py`, `python3 scripts/gen-e3-company.py --check` | passed |
| `scripts/test-checks.sh a`, `b`, `c`, `d` | passed, all 28 files |

The first `lake test` rejected one control, because deciding that two lists are permutations uses `Classical.choice`. The control now gives the permutation explicitly, and `reordered` uses no axiom. The figures above are from the run after that.

All of these passed again on the merge with main `c316fc63`, with 2144 jobs, 41,421 declarations, 41,953 pairs in 906 modules, and 967 modules in the inventory.

Left to CI: the self-tests of the integration scripts and `mypy`. This step doesn't change those scripts.
