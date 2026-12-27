# Report: step REP104 (upper bounds for a source before its search has ended)

27 December 2026 · Claude for Timothy Barbour · Brief [REP104](../TASK-LEAN-AFTER-1017.md) (PR 1033) · Base `6e98e1c3` (PR 1021), which has REP51, REP69 and REP76 · Lean 4.36.0 · New module `Cleap/Bridge/REP104Upper.lean` · Tests `Cleap/Tests/REP104Queries.lean`, `Cleap/Tests/REP104Client.lean` · Trace [REP104](../trace/REP104.md)

## 1. Answer

**A source gives `v` for at most `mass - low (!v)` assignments.** `mass` is the size of its typed world, and `low (!v)` is a lower bound for the other value. This holds at every fuel and budget, whatever was cut, zero fuel included.

**The waiting assignments give no such bound.** A match that was cut for want of fuel waits nowhere. For the query `half` at fuel 0 nothing waits, REP69's client says `exact`, and `false` was counted 0 times. The source gives it once. The world leaves 2 for it.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The theorems

Each assignment gives `true`, `false` or nothing. `Accounts mass text lost` says so. It is proved for every term in a typed world (`accounts_term`) and for the text of every query (`accounts_text`). In the second case the mass is that of the world with all draws of the text.

| Theorem | What it says |
| --- | --- |
| `upper` | the bound. It needs only the lower bound of the other value |
| `gap` | what is too much is the number of assignments that give nothing, and those of the other value that weren't counted yet |
| `upper_meets` | so the bound is met exactly if nothing is lost and the other value is counted to the end |
| `upper_best` | for any two lower bounds that fit into the world, some source meets the upper bound. So nothing better follows from the premises |
| `closed` | lower bounds that make up the world are the counts |

**The premise** is that both numbers are lower bounds for the source (`Lower`). It can be decided for a given text. `lower_run` gets it from any run of REP69's client, if the source gives at least the values of the searched term. For `half` at fuel 0 I proved this for every budget (`half_bounds`). REP96 (PR 1019) proves it for every generated query of REP76's fragment, but it isn't in this base, so I don't use it.

## 3. What the tests show

Counts are written as `true` and `false`.

| Case | Source | Counted | Waiting | Upper bounds |
| --- | --- | --- | --- | --- |
| `half`, fuel 0, 60 nodes | 3 and 1 | 2 and 0 | 0 | 4 and 2 |
| `half`, fuel 1, 60 nodes | 3 and 1 | 3 and 1 | 0 | 3 and 1 |
| `fails`, fuel 1, 1 node | 1 and 1 | 0 and 0 | 2 | 4 and 4 |
| `fails`, fuel 1, 60 nodes | 1 and 1 | 1 and 1 | 0 | 3 and 3 |
| `unused`, fuel 1, 60 nodes | 2 and 2 | 2 and 2 | 0 | 2 and 2 |

* **A strict gap** that no search closes: two of the four assignments of `fails` fail (`fails_strict`, for all lower bounds).
* **An unused draw** counts in the mass. If the mass leaves it out and the counts don't, the bound of `unused` is 0 where the source has 2.
* **No assignments:** an unknown of an empty type makes the mass 0. Then all counts are 0, for any term, although the runtime has an answer.
* **Answers aren't assignments.** `unused` has two answers for four assignments. `hollow` has an answer `false` that stands for none, and to subtract it would leave 0 for `true`, where 1 is right.
* **The premise is needed:** with the counts of another query with the same mass the bound is wrong.

## 4. What is not claimed

* **If no match was cut, the waiting assignments bound the source too, and more tightly** (REP50 proves this for bits). A client can then use them. If a match was cut, only the bound by the world is left.
* **The bound says nothing about which assignments fail.** To subtract failures one needs a proof that they fail at every larger fuel. That is REP107.
* **First unmet obligation:** the premise for every generated query. After PR 1019 it is one application of `low_below`.
* **Trusted:** Lean's kernel, `source%` as the reader of the queries, and the meaning of the text.

I propose no change to the library.

## 5. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,855 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 88,420 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP104Client
```

The three modules are registered as examples, by their own entry files. The generated queries have pins of their own under `Audit/pins`. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed.
