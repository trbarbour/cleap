# Report: step M61 (some remainders fixed, the others left open)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-692.md`, M61 · base: main 7377f536, Lean 4.36.0 · experiment: `Cleap/Bridge/M61Partial.lean` · tests: `M61Tests.lean` · measurement: `scripts/m61` · trace: `doc/trace/M61.md`

**Remainders can be fixed one unknown at a time, and most of them never have to be fixed.** Step M45 looks at every combination of remainders. Here a tree fixes a remainder only where the open question needs it.

- **Exclusions get very small.** Where both methods exclude, 2,293 columns take 2,347 leaves in place of 174,356 cases. All but 19 of the 2,868 exclusions need no remainder at all.
- **Exclusions are still no reason for this step.** Step M30's finder excludes every one of them on the original rows, before anything is eliminated.
- **Points are the gain.** Among the systems that leave a condition on a remainder, the finder gives up on 198. For each of them the search here finds a point, through at least one choice of the hidden unknown. Step M45 finds most of them too, with more classes, and misses 27 columns with too many cases.
- **A common derivation doesn't always exist.** For "even and odd" it is proved that none does (`no_common`).

**Recommendation:** ask the finder about the original rows first. Where it gives up, search here for a point. No rule, table, finder or default is changed by this step.

## 1. The certificate

When a hidden unknown is taken out, step M44 leaves rows for the others, and conditions that a multiple of `d` lies between two bounds. A **class** gives some of the others a remainder by `d` and leaves the rest open.

A **certificate** is a tree. A branching names an open unknown and has one child for each remainder `0, …, d - 1`, in this order. A leaf has one of step M23's derivations, about the rows of its class.

**The rows of a class.** A fixed unknown stands for its quotient, and an open one for itself. A condition `l ≤ d t ≤ -u` becomes one row, `l + u ≤ 0`. First each bound is rounded up as far as all points of the class allow: to a multiple of the greatest common divisor of `d` and the coefficients.

## 2. What is proved

| Theorem | Says |
| --- | --- |
| `partRow_holds` | every point of the class that satisfies a need satisfies its row |
| `partRow_exact`, `due_nil` | if in one of the two bounds each open unknown has a multiple of `d` as its coefficient, the row says **exactly** what the condition says |
| `leaf_sound` | an accepted leaf leaves no point in its class, whatever numbers the open unknowns are |
| `check_sound` | an accepted tree leaves no point at all |
| `one_leaf` | each point is in exactly one leaf of an accepted tree |
| `due_of_fail` | a point of the rows that fails a need shows an unknown whose remainder matters |
| `rows_sound`, `term_excl` | an accepted tree excludes the original rows, and the original term |
| `Reply.solvable`, `solve_result` | a point that is found solves the original rows, and the term has a value |

**An exclusion rests on the check of the tree alone.** The search isn't trusted.

## 3. The search, examples and controls

The search starts with nothing fixed and asks step M30's finder about the rows of the class.

1. An exclusion closes the class with a leaf.
2. A point is tried on the needs. If it satisfies them, the search ends.
3. Otherwise the class is split at an unknown whose remainder matters to a condition that the point fails, or to any condition if there is no point. The condition nearest to an exact row is chosen.
4. If no remainder matters and the finder has no answer, the first open unknown is split.

| Example | Result | Theorem |
| --- | --- | --- |
| `a = 2t`, `a = 2b + 1` | two leaves for four cases; `b` stays open | `clash_found` |
| The same, a tree of one leaf | no derivation can be accepted | `no_common` |
| The same with 58 more unknowns | two leaves for `2 ^ 60` cases | `padded_found` |
| `a + b = 2t`, `a = 2c`, `b = 2e + 1` | three leaves for sixteen cases; `b` is fixed only below an even `a` | `deeper_found` |
| `2b + 1 = 4t` | one leaf, nothing fixed | `half` |
| `a = 2t + 1`, `b = a + 1` | a point in the first class, checked on the original rows | `early_found` |
| `a = 2t`, `b = 3t` | mixed coefficients, remainders by 6 | `mixed_found` |

| Broken certificate or limit | Reply | Theorem |
| --- | --- | --- |
| A child is deleted | refused, with the class and the remainder that is missing | `deleted` |
| A label twice, with the right number of children | refused | `duplicated`, `counting_fails` |
| A child too many, another order | refused | `misplaced` |
| A derivation under the wrong label, a split at an unknown that doesn't help | refused at that class | `moved` |
| The same unknown twice on a way, an unknown that isn't there | refused | `no_unknown` |
| The divisor 0 | refused; its tree would have no children to check | `no_divisor` |
| `b` varies in the leaf of an odd `a` | still excluded, for each `b` | `odd_any` |
| The search is interrupted after one or two of three classes | no answer, and no exclusion | `cut` |
| The finder gives up in every class | open, with the first full class | `undecided` |

## 4. The measurement

`scripts/m61/run.sh` takes step M45's four sets of systems, 4,345 in all, unchanged. It takes out each unknown but the first with step M44, and keeps the 4,813 columns that leave a condition. The limit is 256 classes. Step M45's search gets the same needs and the same limit.

I had looked at the totals before I fixed what is counted. After that look I added rule 4 of the search. Before that, 22 columns stayed open.

| | Known requests | Up to 4 unknowns, any coefficients | Up to 4 unknowns, `0, ±d` | 5 to 7 unknowns |
| --- | --- | --- | --- | --- |
| Columns with a condition | 46 | 1,707 | 1,866 | 1,194 |
| Excluded by both | 1 | 1,003 | 1,117 | 172 |
| Leaves, against all cases | 1, 8 | 1,013, 91,401 | 1,151, 63,014 | 182, 19,933 |
| Lines of the derivations | 1, 8 | 1,025, 91,405 | 1,199, 63,035 | 210, 19,953 |
| Steps of the finder | 2, 16 | 1,172, 78,832 | 1,349, 51,655 | 675, 43,584 |
| Excluded here, too many cases for M45 | 0 | 0 | 0 | 575 |
| A point by both | 45 | 704 | 748 | 419 |
| Classes, against cases | 77, 102 | 993, 2,342 | 1,057, 1,236 | 1,440, 3,709 |
| Steps of the finder | 662, 849 | 5,125, 9,168 | 4,598, 5,859 | 30,536, 53,825 |
| A point here, not by M45 | 0 | 0 | 0 | 27 |
| A point by M45, not here | 0 | 0 | 1 | 0 |

**Coverage.** The largest excluded product has 46,656 cases, and most trees have one leaf. The largest tree has 16. No tree fixes more than three remainders on one way.

**The finder on the original rows** excludes all 2,868 excluded columns. It gives up on 198 systems with such a column, and each of these gets a point here. For 126 of them some column has the point in its first class, with no remainder fixed.

**The search isn't always shorter.** In 340 of the 1,916 columns with a point by both, it looks at more classes than step M45 at cases. The partial classes count too.

**The one point that is missed** is in a class that both searches look at. The finder gets differently divided rows there, and gives up on these.

**Checks of the runs.** The script makes the needs and the rows of each leaf again and works out each derivation line by line with its own code. It puts each point into the original guards. For products up to 4,096 it looks up every vector of remainders, and each is in exactly one leaf. All 4,813 replies agree.

This is a finite computation on generated systems. It says nothing of real queries. No times were measured.

## 5. What this suggests

- **P1. Use it for points, after the finder.** The order is: the finder on the original rows, then this search for each hidden unknown.
- **P2. Try the likely child first.** The children are visited in the order `0, …, d - 1`. The point that failed is close to a remainder that may work, and the tree could be put in order at the end.
- **P3. Choose the hidden unknown.** The first class was enough for 126 of 198 systems, but only through some of their columns.

## 6. Checks, trusted inputs, and what is open

**Commands:** `lake build Cleap.Bridge.M61Tests`; `scripts/m61/run.sh DIR` (about a minute after `lake build`).

**Run locally**, all with exit code 0, on Lean 4.36.0 and main 7377f536 with this step: `lake build --wfail` (2,317 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, `import-bounds.py`, `gen-e3-company.py --check`; `mypy --strict` on the script. **Left to CI:** `scripts/test-checks.sh a` to `d`.

**Compiler settings:** the package's own, through Lake, with `backward.match.sparseCases = false`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M61Tests`. No hole, choice or audit exception.

**Trusted:** Lean's kernel, for every theorem and every example of `M61Tests`. **Finite checks, not proofs:** section 4, where the program runs as compiled code.

**Open:** that the search's own trees are always accepted is tested, not proved; an error would show as the reply `refused`. The tree that is found isn't always the smallest one.
