# Report: step REP96 (when an exact count survives a cut)

27 December 2026 · Claude for Timothy Barbour · Brief [REP96](../TASK-LEAN-AFTER-976.md) (PR 1017) · Base `d4b040b4` (PR 1005), which has [REP69](REPORT-REP69.md) and [REP76](REPORT-REP76.md) · Lean 4.36.0 · New module `Cleap/Bridge/REP96Exact.lean` · Tests `Cleap/Tests/REP96Queries.lean`, `Cleap/Tests/REP96Client.lean` · Trace [REP96](../trace/REP96.md)

## 1. Answer

**An exact count of the searched term is the count of the query if no match was cut for want of fuel.** A spent node budget doesn't matter. REP69's client says `exact` when no waiting path stands for an assignment. That is about the term at one fuel. A path whose match was cut doesn't wait, so it is missing without a trace in `exact`. Only the raw flag `narrowingCut` tells.

The client `judge` returns one of three answers, and each holds its proof:

| Answer | What it proves | When |
| --- | --- | --- |
| `bounds` | the term's counts lie between two bounds, and the text's are at least the lower one | paths with assignments wait |
| `explored` | the counts are those of the term, and for the text a lower bound | nothing waits, a match was cut |
| `justified` | the counts are those of the text | nothing waits and no match was cut, or the counts add up to all assignments |

**For generated queries nothing else is needed** (`judgeQuery`): the agreement proof that `agreement%` makes, and the check that the result is read. The world comes from the text. Any fuel is allowed, zero included, and any budget.

**The third answer always comes** from fuel 1 and the text's node bound on (`judgeQuery_justified`), in REP76's fragment.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. How the condition follows

1. **No cut, no change** (`count_stable`). If no match was cut, the client visits the same paths at every larger fuel. Its whole answer is the same, also when the budget was spent. So the term's exact count is that of a term with enough fuel.
2. **Some fuel is enough** (`text_valued`). At every positive fuel the assignments of the typed world with the value `v` are the ways in which the text gives `v`. This is where REP76's agreement and the completeness of the count enter.
3. **What was counted stays** (`low_below`). Values survive more fuel. So the counts are lower bounds for the text, whatever was cut.
4. **The sum** (`low_full`). An assignment has at most one value. If the lower bounds add up to all assignments, both are right, and no flag is asked.

`judge` needs a `Setting`, which says that the program is typed at every fuel, that its answers are bits, and that beyond every fuel there is one that gives the text's meaning. It says nothing about a run.

I also considered to forbid fuel 0, as REP91 (PR 986) does with its fuel `n + 1`. That is sound for texts without calls. It can't say anything when a later fragment has recursion, where no fixed fuel is enough. The flag works there too, if the `Setting` can be proved.

## 3. The controls

| Control | REP69 `exact` | `judge` | The text |
| --- | --- | --- | --- |
| `known`, one matched unknown, fuel 0 | **yes, 0 and 0** | explored | 1 and 1 (`no_fuel`) |
| `coins`, only coins, fuel 0 | yes, 3 and 1 | justified | 3 and 1 (`coins_only`) |
| `cutFirst`, fuel 1, one node too few | no | bounds from 4 and 2 | 6 and 2 (`short_budget`) |
| `idle`, an unknown that nothing reads | yes, 2 and 2 | justified | 2 and 2 (`idle_unknown`) |
| `cutFirst`, fuel 0: cut after four nodes, first answer later | **yes, 2 and 2** | explored | 6 and 2 (`cut_first`) |
| Empty type, budget spent, a path waits | yes, 1 and 0 | justified | 1 and 0 (`spent_and_right`) |
| Empty type, its branch cut | yes, 1 and 0 | justified, by the sum | 1 and 0 (`cut_and_right`) |
| `cutFails`, fuel 0: the cut match can only fail | yes, 2 and 2 | explored | 2 and 2 (`right_unknown`) |

**An empty queue isn't completeness.** For `known` at fuel 0 the runtime ends with an empty queue and nodes to spare, and has no answer (`empty_queue`). The text has two.

## 4. What is not claimed

* **The condition isn't necessary.** `cutFails` and `cutFirst` give the same answers, flags, nodes and world at fuel 0. The count is right for the first and wrong for the second. So a client that reads only these can't do better than `explored`.
* **The sum can't help a generated query of this fragment** when a match was cut, since a cut path there always has assignments. It matters for types without values, and the two examples with them are written by hand.
* **`worldOf` is the world at the root** of the supply, as in REP77.
* **Integer constraints** aren't in the fragment. The library reports an undecided one as a cut, so the condition would refuse such a count, which is the safe side.
* **"Private"** means that no command, rule or table reads the type.
* **First unmet obligation:** a `Setting` for a program with calls. Its last field, a fuel beyond which the text's meaning is reached, can fail for recursion that doesn't end on some path.
* **Trusted:** Lean's kernel, `source%` as the reader of the query, and the meaning of the text.

I propose no change to the library. If a public count ever offers `exact`, I recommend that it reads both flags in this way.

## 5. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,851 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 88,658 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP96Client
```

The three modules are registered as examples, by their own entry files. The generated queries have pins of their own under `Audit/pins`. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed.
