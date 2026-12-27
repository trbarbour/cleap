# Report: step REP77 (the world of a count from its source)

26 December 2026 · Claude for Timothy Barbour · Brief [REP77](../TASK-LEAN-AFTER-867.md) · Base `a5558f9c`, which has [REP69](REPORT-REP69.md) (PR 893) · Lean 4.36.0 · New module `Cleap/Bridge/REP77Source.lean` · Tests `Cleap/Tests/REP77Client.lean` · Trace [REP77](../trace/REP77.md)

## 1. Answer

**Yes, for a small typed language over nested finite types.** REP69's client stops when no waiting path stands for an assignment. It believes the list of unknowns that it is given, and with an entry left out it calls a wrong count exact. Here the list comes from the source, and the evidence for it is a theorem about every text (`Src.typed`). It exists before the search starts.

* **No premise is left** (`counted_exact`). If the client accepts a list and says `exact`, its counts are those of the source, and so are the runtime's at every larger budget.
* **An omission can't hide behind weight 0** (`missing_refused`). The list is compared with the source and not with the paths that were seen. So the answer doesn't depend on the budget or on the weights.
* **If all types have values, nothing is saved** (`counted_full`), and the weights are extra work (section 5).

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The source

`Src Γ none` is a program that gives a bit. `Γ` lists its unknowns with their types, whether it uses them or not. It may return a bit, fail, compare two names of one type, or match on a name with one arm for each constructor. Names and arms are typed, so a wrong type or a missing arm doesn't compile.

| Theorem, for every text | What it says |
| --- | --- |
| `Src.typed` | each unknown has one name, the term is scoped, and every path fits the world |
| `Src.valued` | the assignments with the value `v` are the inputs for which the text gives `v` |
| `Src.reads` | each answer is a bit, read rightly |

`Src.eval` gives the meaning on ordinary values and doesn't mention a search.

**An arm that is never reached.** A text may match one unknown twice, and use a field in an arm that the first match excludes (`againS`). A check that walks through the term refuses this. The theorem covers it, because it follows the paths of the search.

## 3. The comparisons

| Source | Raw flag | `exact` | Count of `true`, `false` | Nodes |
| --- | --- | --- | --- | ---: |
| `belowS`: a search below `some (e : Empty)` | cut | yes | 6, 0 | 2 |
| `siblingS`: `none`, `bad (e : Empty)`, `good (b : Bool)`, budget 2 | cut | **no** | 1, 0 | 2 |
| `siblingS`, budget 60 | clear | yes | 2, 1 | 6 |
| `oneS`: the six values | clear | yes | 5, 1 | 5 |

After two nodes of `siblingS` the next path has weight 0, but the inhabited sibling waits behind it.

**Other lists of unknowns.** The client of REP69 calls each of these counts exact.

| List | It says | Right | The check against the source | A check of the term alone |
| --- | --- | --- | --- | --- |
| `belowS` without its second unknown | 1, 0 | 6, 0 | missing | refuses |
| `idleS` without an unread unknown of an empty type | 5, 1 | 0, 0 | missing | **accepts** |
| `oneS` with a stale name of five values | 25, 5 | 5, 1 | extra | **accepts** |
| `oneS` with a stale name of an empty type | 0, 0 | 5, 1 | extra | **accepts** |
| `oneS` with its unknown under a stale name | 12, 6 | 5, 1 | missing | not tried |
| `oneS` with a wrong type | 2, 1 | 5, 1 | missing | not tried |

So the source is needed. No check of the term can find an unknown that the term doesn't mention.

## 4. Three answers that are kept apart

1. **The raw reply** (`counted_raw`): the runtime's own, with its cut flag, for the nodes that were visited.
2. **The exact count** (`counted_exact`), when the client says so.
3. **The whole traversal** (`counted_whole`): every path at every depth fits the world, also where the search never goes. For a source this always holds.

They differ for bare terms (`three_answers`). `bent` has a match with the wrong arities below `some _`.

| Term | Raw flag | `exact` | Every arm fits | It says | Right |
| --- | --- | --- | --- | --- | --- |
| a good term, `x` with an empty type inside | cut | yes | yes | 6, 0 | 6, 0 |
| `bent`, `x` with an empty type inside | cut | yes | **no** | 6, 0 | 6, 0 |
| `bent`, `x` with values | clear | yes | **no** | 11, **25** | 11, 0 |

In the second line the search is cut before the malformed path. Every path up to the cut fits (`bent_not_whole`), and the count happens to be right. In the third line the same fault gives a wrong number that is called exact. A `Src` can't express `bent`.

## 5. The overhead where every type has values

`readAll` matches on `n` unknown bits in turn.

| Query | Nodes, client and runtime | Weighings | Looks |
| --- | ---: | ---: | ---: |
| the six values | 5 | 5 | 10 |
| 2 bits | 7 | 7 | 14 |
| 4 bits | 31 | 31 | 124 |
| 6 bits | 127 | 127 | 762 |
| 8 bits | 511 | 511 | 4,088 |

The check of the list takes place once, before the search. In a rough measurement it took less than 0.05 ms, where the search took 1 to 34 ms. In the same measurement, the client that weighs took 1.2 to 1.9 times as long as a search that weighs only its answers. This was interpreted code, two runs with a mean of 20 each, and the two runs differ by up to 70%. The counts in the table are the reliable part. Those for 6 and 8 bits were computed outside the tests.

## 6. Where it stops

* **The first obstruction is the language.** All unknowns are declared in front, there are no calls and no recursion, and results are bits. No `@[logic]` query is read into `Src`. For a generated query, agreement with a text would have to be proved, as REP67 and REP76 do for bits.
* **The names of the unknowns are `[0]`, `[1]` and so on**, and not those that the generator gives.
* **`exact` is about one search without fuel**, since the language has no recursion.
* **The check compares lists as they are.** Another order is refused as well.
* **Trusted:** Lean's kernel, and `Src.eval` as the meaning of a text.

**Surprise:** none in the result. REP51's premise about terms (`Within`) is too strong for texts with an arm that is never reached, so `Src.hands` argues along the paths.

I propose no change to the library.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,683 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 85,305 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP77Client
```

Both modules are registered as examples, by their own entry files. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed. The tests have no generated queries, so there are no new pin files.
