# Report: step REP105 (what no client can tell from a search without fuel)

27 December 2026 · Claude for Timothy Barbour · Brief [REP105](../TASK-LEAN-AFTER-1017.md) (PR 1033) · Base `d6dcdf9a` (PR 1078), which has [REP96](REPORT-REP96.md) (PR 1019) · Lean 4.36.0 · New module `Cleap/Bridge/REP105Same.lean` · Tests `Cleap/Tests/REP105Queries.lean`, `Cleap/Tests/REP105Client.lean` · Trace [REP105](../trace/REP105.md)

## 1. Answer

**At fuel 0 no client can say when a count is right, whatever it looks at.** Three generated queries give the same term there, so every search of them is the same. The counts of their texts differ. The client says 2 and 2 for all three, and that is right for one.

**The hidden observation is what the branches of the cut match give.** One unit of fuel shows it. From fuel 1 on, an exact count is always right (`exact_right`), and queries that look the same have the same counts (`seen_ways`). So such a pair exists at fuel 0 only.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The three queries

Each has two coins `c`, `d` and an unknown `x`. If `c` is `true`, the result is `d`. If not, `x` is matched, and that match is cut at fuel 0. `cutFirst` and `cutFails` are REP96's.

| Query | Behind the cut match | Counts of the text | Client at fuel 0 | Client at fuel 1 |
| --- | --- | --- | --- | --- |
| `cutFirst` | `true` | 6 and 2 | 2 and 2 | 6 and 2 |
| `cutFails` | nothing | 2 and 2 | 2 and 2 | 2 and 2 |
| `cutFalse` | `false` | 2 and 6 | 2 and 2 | 2 and 6 |

At fuel 0 the client says more: exact, nothing waits, one kind of cut (a match for want of fuel), the node budget not spent, 7 nodes, the values `false` and `true`. All of it is the same for the three.

## 3. The theorems

**What is seen.** `Seen` has the typed world and the generated program's whole term at every place. That is more than a client gets. REP69's answer at every budget, with its costs, and the runtime's reply are functions of it (`client_seen`, `reply_seen`).

* **`no_rule`, `undecided`:** no predicate on any part of what is seen says when the count is right, at any budget from 7 nodes on. The predicate needn't be computable. `undecided_client` says it for the client's answers at all budgets together.
* **`no_counts`, `uncounted`:** no function of it gives the counts, for either value.
* **`both_inside`, `widest`:** bounds that are right for every query go at least from 2 to 6 here, for both values. The client's lower bound 2 and what the other value leaves of the 8 assignments, 6, are exactly these. So they can't be improved here.
* **`check_iff`, `text_decides`:** the answer and the text together decide.

REP96 showed for two of these queries that the reply and the world agree, at one budget. New are the costs and all budgets, the theorems, the third query, and that no positive fuel has such a pair.

## 4. What is not claimed

* **It is about REP76's fragment.** There one unit of fuel is enough for every query, as no match calls another. For programs with calls I expect such pairs at every fuel, and haven't built one.
* **A rule may still be right for some queries**, or be sufficient only. REP96's is.
* **First unmet obligation:** a family of pairs, one for each fuel, for programs with calls.
* **Trusted:** Lean's kernel, `source%` as the reader of the queries, and the meaning of the text.

I propose no change to the library.

## 5. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,991 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 91,452 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP105Client
```

The three modules are registered as examples, by their own entry files. The generated query has pins of its own under `Audit/pins`. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed.
