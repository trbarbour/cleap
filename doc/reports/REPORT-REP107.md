# Report: step REP107 (failures that stay failures)

27 December 2026 · Claude for Timothy Barbour · Brief [REP107](../TASK-LEAN-AFTER-1017.md) (PR 1033) · Base `1456731c` (PR 1094), which has [REP96](REPORT-REP96.md) (PR 1019) · Lean 4.36.0 · New module `Cleap/Bridge/REP107Fail.lean` · Tests `Cleap/Tests/REP107Queries.lean`, `Cleap/Tests/REP107Client.lean` · Trace [REP107](../trace/REP107.md)

## 1. Answer

**Failures can certify a count while a match is still cut.** If the assignments counted with `true`, those counted with `false` and those that can never give a value make up the world, the counts are those of the text (`certify`). For the query `hopeless` this proves 2 and 2 at fuel 0, where the match on `x` is cut and REP96's condition doesn't hold.

**Two sources of such failures**, each with a proof for every larger fuel:

1. **The search.** An assignment that satisfies no answer, no cut path and no waiting path is closed for good (`Dead.search`). The number is what those paths leave of the world (`search_mass`).
2. **The shape of the term.** A demand whose match has no `true` in its branches leaves nothing, whatever the match does (`ensure_barren`). This needs no search and doesn't resolve the cut.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The theorems

* **`fail_stays`:** a failure at one fuel is a failure at every larger one. A cut isn't.
* **`Dead.apart`:** no assignment of a set of failures gives a value, at any fuel. So nothing is subtracted twice.
* **`upper`:** a source gives `v` at most `size - low (!v) - dead` times.
* **`open_above`:** from a search alone, a source gives `v` at most as often as it was counted, with the assignments of the cut and the waiting paths added. The cut paths must be in it.
* **`failed_closed`:** a path that the search filed under failure is closed with all of its assignments.

They hold for every `Setting` of REP96, so for every generated query of REP76's fragment.

## 3. The tests

Counts are written as `true` and `false`. "Cut" is the number of assignments of the cut paths.

| Query, fuel | Text | Counted | Closed by the search | Cut | Certified |
| --- | --- | --- | --- | --- | --- |
| `hopeless`, 0 | 2 and 2 | 2 and 2 | 2 | 2 | yes, with the proof about the cut path |
| `cutFails` (REP96), 0 | 2 and 2 | 2 and 2 | 0 | 4 | yes, with the proof about the cut path |
| `hopeful`, 0 | 3 and 2 | 2 and 2 | 2 | 2 | **no set of failures can** (`hopeful_refused`) |
| `hopeful`, 1 | 3 and 2 | 3 and 2 | 3 | 0 | the numbers add up to 8 |
| `oneFails`, 0 | 1 and 2 | 1 and 2 | 1 | 0 | the numbers add up to 4 |
| `refused`, 1 | 1 and 1 | 1 and 1 | 2 | 0 | the numbers add up to 4 |

* **`hopeless` and `hopeful` show the same search at fuel 0.** Only the proof about the cut path tells them apart.
* **An empty branch:** for `d = true` both have a branch that fails at once. Its 2 assignments are closed at fuel 0.
* **One failure below a decision:** in `oneFails` the decision `x = true` has two assignments, and one fails. To subtract both would leave 0 for `true`, where 1 is right. No set of failures has two (`oneFails_prefix`).
* **A guard refuses without a failed path:** `x =:= y` removes 2 of 4 assignments, and the search files no failure. A client that adds up only the failed paths misses them.
* **A cut path without assignments** needs no proof (`vacant_right`, with an empty type).

## 4. What is not claimed

* **The proof about a cut path is written by hand**, for each query. The rule covers a demand without `true` behind known decisions, and nothing more. It doesn't look into conditions on other unknowns.
* **The numbers are computed over all assignments** in `Dead.mass`. For the search's own failures `search_mass` avoids that, but a joined set still needs it.
* **REP76's fragment only.** A program with calls needs its own `Setting`.
* **First unmet obligation:** a checker on the text that finds such dead branches and returns the proof.
* **Trusted:** Lean's kernel, `source%` as the reader of the queries, and the meaning of the text.

I propose no change to the library.

## 5. Checks and reproduction

On the base above, all with success: `lake build --wfail` (3,007 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 92,032 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP107Client
```

The three modules are registered as examples, by their own entry files. The generated queries have pins of their own under `Audit/pins`. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed.
