# Report: step REP25 (does renaming hidden names commute with the solver's label?)

25 December 2026 · Claude for Timothy Barbour · Brief [TASK-LEAN-AFTER-554, REP25](../TASK-LEAN-AFTER-554.md) · Trace [`doc/trace/REP25.md`](../trace/REP25.md) · Started from the round's base `699aec04` · Theorems [`REP25Label`](../../Cleap/Bridge/REP25Label.lean), [`REP25Search`](../../Cleap/Bridge/REP25Search.lean) · Controls [`Cleap/Tests/REP25Rename.lean`](../../Cleap/Tests/REP25Rename.lean)

## 1. Answer

**Yes, and at the same work limit.** Rename the roots of a branch by a bijection, and rename its typing context with it. Then the label is *equal*: dropped, unresolved, or witnessed by the same point (`leafLabel_ren`). No later credit is needed.

**This needs very little.** It holds for every solver, not only the interval closer, at every radius and credit. The branch needn't be valid, well-scoped or typed.

**It holds for whole rounds too.** The search on the renamed program gives the same labels in the same order, the same flags and the same counts. Its answers and refusals are the original ones with the names replaced (`searchB_ren`).

**Three things break it:**

| What goes wrong | Effect | Evidence |
| --- | --- | --- |
| The typing context isn't renamed | the label may become unresolved at every credit, but it never becomes another label | `label_context`, `left_behind` |
| The log's order changes as well | dropping still agrees at every credit, but the point may need a later one | `atoms_dropped`, `atoms_found`, `other_order` |
| Two names become one | a branch with a point can be dropped | `merged`, `capture` |

The runtime is unchanged, and no change is proposed.

## 2. Why the label is equal

1. **Interning only compares names.** The columns are listed in the order in which names occur in the log, followed by the unknowns that the map leads to. No step sorts names or looks inside them. So the renamed branch has the renamed columns in the same places (`interned_ren`, `cols_ren`).
2. **The rows mention places, not names.** So the list of atoms that the solver receives is the same list, not just an equivalent one (`exactStore_ren`, `store_ren`).
3. **The solver sees nothing else.** Its answer is therefore equal, whatever it does with the list.
4. **The point goes back to the log's columns** by place. Entry `k` belongs to the renamed column `k` (`read_ren`), and a name that the renaming leaves alone keeps its value (`read_visible`).

The first step would fail if the store ever sorted its columns by name. That matters for one suggestion in REPORT-REP19: sorting the columns would make labels independent of the guards' order, but **a sort by name would lose the property proved here**. A canonical order must not depend on private names.

## 3. The example

The private `x` has `2x = 2` and the visible `y` has `y ≤ 1`. The swap exchanges the root of `x` with another private root and fixes `y`.

| | Private root `[2]` | Private root `[3]` | Root `[3]`, log reversed |
| --- | --- | --- | --- |
| Columns | `x, y` | `x', y` | `y, x'` |
| Credit 5 | unresolved | unresolved | **witnessed**, `y = 0, x' = 1` |
| Credit 6 | unresolved | unresolved | not run |
| Credit 7 | witnessed, `x = 1, y = 0` | witnessed, `x' = 1, y = 0` | not run |
| From credit 50 on | not claimed here | not claimed here | witnessed (proved) |

The swap changes nothing. The reversed log is what makes the difference, as in REP19. Two programs reach this at credit 5: with the guards in one order both names give a witnessed candidate, and with the other order the candidate is unresolved (`search_order`).

A second example has decisions (`z = c + 1`, with `c` an alias of `y`). There each of the three labels occurs, equal on both sides (`three_labels`).

## 4. The typing context

The context has one use in the leaf check: every column must be a number, or the store isn't built and the label is unresolved. So two contexts give one label, unless one of them stops the store (`label_context`).

With the old context, a renamed branch whose new root isn't a number there is unresolved at *every* credit (`untyped_unresolved`). A branch that should be dropped is kept (`drop_lost`). In the search the program is refused earlier, when the atom is posted (`search_context`). **So the mistake loses answers or refutations, but it can't produce a wrong point or a wrong refutation.**

If the context gives both private roots the same type, renaming it changes nothing, and it can stay.

## 5. What a client may rely on

| Situation | Relation that is justified |
| --- | --- |
| Branch and context renamed by one bijection | equal labels at every credit, for every solver |
| Program and context renamed by one bijection | equal rounds up to the names, at every credit and budget |
| Waiting branches renamed each in its own way, if the program mentions none of the names that change and the context treats them alike | the same number of answers in the same order, with equal labels (`round_moved`, `labels_moved`) |
| The renamed map, and the renamed atoms in any order (`AtomsUpTo`) | dropping agrees at every credit. A point needs a credit from `enough` on |
| Branches with the same models after the renaming (REP13's `SameUpTo`) | never dropped against witnessed. A point needs a credit from `enough` on (`upTo_opposed`, `upTo_found`) |

The last two rows are REP19's results, carried over. They are about `refSolverC intervalCloser r`, and the last one needs valid branches.

**Points are carried over by names.** For a pure renaming the vector is the same. If the log's order differs as well, the point has to be moved to the other columns, and then the checker accepts it (`upTo_replay`).

## 6. Limits

* **Bijections of root names only.** A name keeps its argument suffix. Replacing a root by a field of another unknown isn't a renaming in this sense.
* **Whole rounds only for `N.L`**, since REP13 renames programs of `N.L`. The theorem about one branch doesn't mention programs.
* **No cache key is proposed.** The results say when two branches get equal labels. They don't say that a cache may treat them as one entry, since names in the answers still differ.
* **The direction of an alias** belongs to step REP22 and isn't treated here.
* **Below `enough`**, nothing is claimed about points of branches that differ in more than their names.

**No decision is needed from Tim.**

## 7. Trusted inputs and checks

Trusted: Lean's kernel. Sections 1, 2, 4 and 5 rest on quantified proofs. The labels at the credits named in section 3 are finite examples that the kernel evaluates. Credits are counted solver calls, not time. No sampling and no conjecture is used. Axioms are at most `propext` and `Quot.sound`, pinned in the tests; `label_context` uses none.

Effective settings: Lean 4.36.0 and the options of `lakefile.toml` (`autoImplicit` and `relaxedAutoImplicit` off, `backward.match.sparseCases` off). The new files set no option. Four cores, 25 December, on `699aec04` plus this step.

| Command | Outcome |
| --- | --- |
| `lake build --wfail` | passed, 2098 jobs |
| `lake test` | passed: 40,876 declarations, no violations; the two uses of `Classical.choice` are those already on the exception list |
| `lake exe coverage` | passed: 41,676 pairs in 883 modules |
| `lake exe inventory` | passed: 944 modules, no excepted edge |
| `check-owner-imports`, `check-source-deps`, `check-forbidden`, `check-guard-order`, `check-classical`, `check-compat`, `check-trace` in `scripts/` | passed |
| `python3 scripts/import-bounds.py`, `python3 scripts/gen-e3-company.py --check` | passed |
| `scripts/test-checks.sh a`, `b`, `c`, `d` | passed, all 28 files |

On the merge with main `17cd2ef4` every row but the last passed again, with 2160 jobs, 41,556 declarations, 41,953 pairs in 914 modules, and 975 modules in the inventory. The last row is left to CI there.

Left to CI: the self-tests of the integration scripts and `mypy`. This step doesn't change those scripts.
