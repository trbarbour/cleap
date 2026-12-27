# Report: step REP114 (intervals with known failures)

27 December 2026 · Claude for Timothy Barbour · Brief [REP114](../TASK-LEAN-AFTER-1033.md) (PR 1147) · Base `b19ded70` (PR 1143), which has [REP104](REPORT-REP104.md) (PR 1081) and [REP107](REPORT-REP107.md) (PR 1104) · Lean 4.36.0 · New module `Cleap/Bridge/REP114Interval.lean` · Tests `Cleap/Tests/REP114Queries.lean`, `Cleap/Tests/REP114Client.lean` · Trace [REP114](../trace/REP114.md)

## 1. Answer

**The two steps join.** A text gives `v` at least `low v` times, and at most as often as the world has assignments, less those counted with the other value, less those that are known to give nothing (`inside`). This holds at every fuel and budget, also while a match is cut.

**Nothing is taken off twice.** The assignments counted with `true`, those counted with `false` and the known failures are three disjoint sets (`counted_apart`, `counted_dead`). So the upper bound is itself a number of assignments: those that are in neither of the last two sets (`high_points`). Two sets of failures may overlap. They are joined as sets, and the joined number is the sum less what is in both (`or_and`).

**When the bounds meet, the result is exact.** Both intervals are equally wide, so they meet for one value exactly if they meet for the other, and exactly if REP107's certificate holds (`meet_iff`). The client `interval` then returns the counts with the proof that they are right (`Interval.exact?`). Otherwise its result says that it is an interval.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The theorems

* **`high_gap`:** the upper bound is too large by exactly two things. One is the failures that aren't known. The other is the assignments of the other value that weren't counted.
* **`high_best`:** nothing better follows from the lower bounds and the failures alone.
* **The two earlier bounds are special cases.** Without failures it is REP104's (`high_none`). With the failures that a search has closed it is REP107's bound from the cut and the waiting paths (`high_search`).
* **Runs can be mixed:** the lower bounds may come from one run and the failures from another. `inside` asks only that both are about the same text.
* **`later_kept`:** an assignment that gives a value at some fuel is in no set of failures.

They hold for every `Setting` of REP96, so for every generated query of REP76's fragment.

## 3. The tests

Each interval is for `true`, then for `false`.

| Query, fuel | Text | Failures used | Intervals | Exact |
| --- | --- | --- | --- | --- |
| `hopeless`, 0 | 2 and 2 | none | 2–6, 2–6 | no |
| `hopeless`, 0 | 2 and 2 | those of the search | 2–4, 2–4 | no |
| `hopeless`, 0 | 2 and 2 | those from the shape of the term | 2–4, 2–4 | no |
| `hopeless`, 0 | 2 and 2 | both | 2–2, 2–2 | **yes** |
| `hopeful`, 0 | 3 and 2 | those of the search | 2–4, 2–4 | no |
| `hopeful`, 1 | 3 and 2 | those of the search | 3–3, 2–2 | yes |
| `half`, 0 | 3 and 1 | none, or those of the search | 2–4, 0–2 | no |
| `half`, 1 | 3 and 1 | none | 3–3, 1–1 | yes |
| a world without assignments | 0 and 0 | none | 0–0, 0–0 | yes |

* **Overlap** (`overlap`): for `hopeless` at fuel 1 the search has closed 4 assignments, and the 2 from the shape are among them. The sum is 6, and it would leave 0 for `true`, where 2 is right.
* **A cut isn't a failure** (`cut_no_failure`): in `hopeful` the cut path has 2 assignments, and one succeeds at fuel 1. To take the path off would leave 2 for `true`, where 3 is right. No set of failures makes the bounds meet there (`hopeful_open`).
* **`half` has no failure at all** (`half_none`), so more fuel is the only way.
* **Mixed runs** (`two_runs`): the counts of `hopeless` at fuel 0 are certified by the failures of the search at fuel 1.
* **A cut path without assignments** (`vacant_rows`) leaves the interval closed.

**Answers are kept apart from assignments** (`twice_rows`). The query `twice` has one value, two answers with it, and 6 assignments. Only the last number goes into the interval. With the number of answers in its place, up to 4 assignments would seem left for `false`, where there are none.

## 4. What is not claimed

* **The failures from the shape of a term are still proved by hand** for each query, as in REP107.
* **`Dead.mass` is computed over all assignments.** For the failures of one search `high_search` avoids that. A joined set still needs it, so this is no client for large worlds.
* **REP76's fragment only.** A program with calls needs its own `Setting`.
* **First unmet obligation:** the size of a joined set from paths alone, without a walk over the assignments. For two overlapping lists of paths that needs their intersections.
* **Trusted:** Lean's kernel, `source%` as the reader of the queries, and the meaning of the text.

I propose no change to the library.

## 5. Checks and reproduction

On the base above, all with success: `lake build --wfail` (3,149 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 95,224 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP114Client
```

The three modules are registered as examples, by their own entry files. The generated query has pins of its own under `Audit/pins`. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed.
