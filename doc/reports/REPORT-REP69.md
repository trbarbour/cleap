# Report: step REP69 (a count that stops when nothing is left to count)

26 December 2026 · Claude for Timothy Barbour · Brief [REP69](../TASK-LEAN-AFTER-811.md) · Base `dcb1d358`, which has [REP59](REPORT-REP59.md) (PR 837) · Lean 4.36.0 · New module `Cleap/Bridge/REP69Stop.lean` · Tests `Cleap/Tests/REP69Client.lean` · Trace [REP69](../trace/REP69.md)

## 1. Answer

**The client works, and it gains only where a type inside the world is empty.** `count` searches as the runtime does and keeps the total weight of the waiting paths. A path's weight is the number of assignments that it stands for. The client stops when the total is 0.

* **It stops at the first moment** at which nothing is left to count (`count_first`).
* **Its count is then exact** at this fuel, and the runtime's search gives the same count at every larger budget (`count_exact`). This needs REP59's premises: the paths fit the types, and the reader is right.
* **A larger budget changes nothing** in what it returns, with no premise at all (`count_more`).
* **The raw flag is preserved.** The client's reply is the runtime's for the budget that was used, with answers, flags and node count (`count_reply`). `exact` is a separate field, so a result can say both "exact" and "cut".
* **If every type inside the world has a value, it never stops before the runtime** (`count_full`). The weights are then pure overhead.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The examples

`hollow` asks whether an unknown of `none | some (e : Empty)` is `none`. `below` searches a second unknown under `some _`. `sibling` reads `none | bad (e : Empty) | good (b : Bool)`.

| Query | Nodes, client and runtime | Count of `true`, `false` | Raw flag of the client |
| --- | --- | --- | --- |
| `hollow` | 2, 3 | 1, 0 | cut |
| `below` | 2, 7 | 6, 0 | cut |
| `sibling` | 6, 6 | 2, 1 | clear |
| the six values of REP59 | 5, 5 | 5, 1 | clear |

**The total must be 0, not one weight** (`sibling_rows`). After two nodes of `sibling` the next path weighs 0, and behind it waits one of weight 2. A client that stopped there would say 1 and 0 instead of 2 and 1.

## 3. A client that wants the answers must go on

The runtime's full search of `hollow` has a second answer: `false`, on the path `some _`. It stands for no value, so the count is right without it. The list of answers isn't complete. For `below`, the client has one answer of four (`answers_missing`).

* **What can't be missing** (`nothing_new`): if an assignment satisfies a later answer, it already has an answer with the same value.
* **What can be missing** is an answer whose path nobody can complete. A client that shows answers or paths, or compares lists of answers, has to read the raw flag and continue.

## 4. The cost

Each path is weighed once, when it enters the queue. The number of weighings is the number of nodes plus the paths that wait at the end (`count_sizes`). A weighing looks into the path at least once for each unknown of the world, whether the query uses it or not (`count_looks`).

| Query | Nodes saved | Weighings | Looks |
| --- | ---: | ---: | ---: |
| `below` | 5 of 7 | 3 | 7 |
| `sibling` | 0 of 6 | 6 | 10 |
| the six values | 0 of 5 | 5 | 10 |
| the six values, with an idle second unknown | 0 of 5 | 5 | 15 |

Weighing the whole queue before each node would take 10 weighings for `sibling`. The number of looks counts places. Each look also searches a list of the path's length, and I measured no time.

## 5. Fuel, and a world with an entry left out

**Exact is about one fuel** (`fuels`). One program has the exact count 1 at fuel 0 and 5 at fuel 1. The flag for fuel is handed on.

| Entry left out | The client says | Right | Does a premise fail? |
| --- | --- | --- | --- |
| the second unknown of `below` | 1, 0, **exact** | 6, 0 | yes, `Typed` |
| the first unknown of `below`, which holds the empty type | 11, 1, **exact** | 6, 0 | yes, `Typed` |
| an unknown of an empty type that the query never asks for | 5, 1, **exact** | 0, 0 | **no** |

* **A run-time check of the paths can't find the first omission** (`without_y_unseen`). Each path that the client weighed fits the short world, because it stops before the query asks for the missing unknown.
* **No premise on the query can find the last one** (`without_idle`). The count is right for the smaller world. The world has to come from the source, as in REP35.

## 6. Where it stops

* **The first obstruction is the world.** The client needs the types of all unknowns, and the runtime doesn't have them. `exact` is only as good as that list.
* **Finite types, `Bool` results, one round**, as in REP59. `Typed` is proved by hand for each query.
* **Nothing about the generator, and no command uses this.**
* **Trusted:** Lean's kernel, and REP51's values as the meaning of a type.

**Surprise:** `without_y_unseen`. Stopping early also skips the part of the search that would have shown the mistake.

I propose no change to the library.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,611 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 83,656 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP69Client
```

Both modules are registered as examples, by their own entry files. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed. The tests have no generated queries, so there are no new pin files.
