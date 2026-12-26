# Report: step REP59 (bounds on a count for unknowns of nested types)

26 December 2026 · Claude for Timothy Barbour · Brief [REP59](../TASK-LEAN-AFTER-754.md) · Base `98aa865e`, which has [REP50](REPORT-REP50.md) (PR 778) and [REP51](REPORT-REP51.md) (PR 786) · Lean 4.36.0 · New module `Cleap/Bridge/REP59Interval.lean` · Tests `Cleap/Tests/REP59Nested.lean` · Trace [REP59](../trace/REP59.md)

## 1. Answer

**REP50's bounds hold for unknowns of nested finite types, at one fuel.** The lower bound is the sum of the shares of the answers `v`. The upper bound adds the assignments of the paths that still wait. A share is now REP51's product over the unread places.

* **The count lies between the bounds at every budget** (`valued_between`), and more budget never widens them (`nested`).
* **A cut can wait for nothing.** With an empty type a path can wait that has no completion (`hollow_cut`). So zero width no longer means that the budget sufficed.
* **What zero width does mean:** every waiting path stands for no assignment (`meet_iff`, `waiting_zero`). The count is then exact at this budget and at every larger one (`meet_exact`), although the reply says "cut".
* **If every type inside the world has a value, REP50's equivalence is back** (`meet_iff_reply`): the bounds meet exactly if the budget wasn't exceeded.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. What is assumed

| Premise | Meaning | What happens without it |
| --- | --- | --- |
| `Typed.nodup` | the unknowns are listed once | `listed_twice`: the bounds say 17, the count is 30 |
| `Typed.linked` | each path fits the types; REP51's `Within` gives it | `wrong_type`: the bounds say 2, the count is 1 |
| `Typed.good` | the library's scope condition | not tried |
| `Reads` | the results are read correctly | `unread`: the bounds say 0, the count is 1 |

**The decoding is explicit** (`source_between`). It takes a function from assignments to source values that reads each source value once, and the source's result as a function on these values. The tests decode `Outer` and `Outer × Two` and compare with counts of ordinary Lean values, for every budget (`enclosed`).

## 3. The examples

`Outer` is `none | some (c : Two)` with `Two` = `none | two (a b : Bool)`: six values. The entries are the bounds for `true` after each node.

| Query | Budgets | Bounds |
| --- | --- | --- |
| `x` is `none` or `some (two _ _)` | 0 to 5 | 0–6, 0–6, 1–6, 1–6, 1–5, **5–5** |
| an alias, `x` is `some c` and `c =:= y` | 1 to 4 | 0–30, 0–25, 0–5, **5–5** |
| `x =:= y` below two constructors | 5 to 10 | 0–24, 0–20, 0–4, 0–4, 0–2, **2–2** |
| `none` or `some (e : Empty)`, is it `none` | 0 to 3 | 0–1, 0–1, **1–1 (cut)**, 1–1 |

**An alias lowers the upper bound at once**, from 25 to 5, before there is an answer.

## 4. Three things that look alike

| Observation | What it says | Example |
| --- | --- | --- |
| the queue isn't empty (the reply's flag) | there is work left | all of them |
| the waiting assignments are positive | the count isn't known yet | `refused`: one assignment waits, and a guard refuses it later |
| the waiting assignments are 0 | the count is known, for every value | `hollow_cut`, `saved`, `nothing` |

* **What it saves** (`saved`). If the branch below `some (e : Empty)` searches another unknown, the count is known after 2 nodes. The reply says "cut" until 7.
* **A value for each unknown isn't enough** (`hollow_full`). `none | some (e : Empty)` has a value itself. Every type inside must have one, which `full` computes.
* **An unread unknown without values** makes every bound 0, before the first node (`nothing`).

## 5. One traversal

`measured` is the runtime's search loop, which also hands back the queue that the runtime drops. Its first part **is** the reply of `searchAt`, with answers, flags and node count (`measured_reply`, without axioms). Its second part is the bounds (`measured_between`). The library's search and its reply are unchanged.

## 6. Where it stops

* **One fuel** (`one_fuel`). A program that is cut by fuel has bounds 1–1 at fuel 0 and the count 5 at fuel 1. Bounds of different rounds must not be added.
* **Finite types and results of type `Bool`**, as in REP51. `Within` and `Good` are proved by hand for each query.
* **The world must be known.** The bounds need the types of all unknowns, and the runtime doesn't have them.
* **Nothing about the generator.**
* **Trusted:** Lean's kernel, REP51's `Val` as the meaning of a type, and the source function that a user of `source_between` gives.

**Surprise:** the possible early stop in section 4. It isn't in REP50, where every waiting path has a completion.

I propose no change to the library. A search that stops when no waiting path has a completion would need the types at run time, and it gains only where types are empty.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,505 jobs), `lake build --no-build --wfail`, `lake test` (43,257 declarations audited), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP59Nested
```

Both modules are registered as examples, by their own entry files. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed. The tests have no generated queries, so there are no new pin files.
