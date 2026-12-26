# Report: step REP64 (the count of every program with calls, after a last demand)

26 December 2026 · Claude for Timothy Barbour · Brief [REP64](../TASK-LEAN-AFTER-811.md) · Base `01be3ec8`, which has [REP55](REPORT-REP55.md) (PR 816) and [REP56](REPORT-REP56.md) (PR 819) · Lean 4.36.0 · New module `Cleap/Bridge/REP64Read.lean` · Tests `Cleap/Tests/REP64Calls.lean` · Trace [REP64](../trace/REP64.md)

## 1. Answer

**Yes, REP55 and REP56 combine, and no larger bound is needed.** Take a program that calls earlier closed definitions. Put `match p with | true => true | false => false` around it, once. Then, for **every** such program, the shares of the answers `v` add up to the number of ways in which the source gives `v` (`Body.count_read`).

* **The premises** are positive fuel and a budget of at least `p.nodes ds`. This is REP56's bound of the program and the definitions as they were. The check that the result is read is gone.
* **No definition is changed.** One demand at the end covers every unread result below it, at any depth of calls.
* **It holds for both kinds of names**: labels given out in one pass, at every place and from every first label, and [REP40](REPORT-REP40.md)'s names, made from the place of the call at run time (`Call.count_read`). REP40's names also need fresh labels, which is a check on the source.
* **Without the longer search** the same count follows from the unchanged program, if its open answers are split afterwards (`Body.count_halves`).

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. Why the old bound is enough

The demand asks two more nodes for each open answer. An open answer leaves its bit unasked, and the old bound had already charged for asking it (`Body.opens_nodes`). REP55 proves this by moving the match to the ends of the program, which gives the same term. Written-out calls are such a program, so the first half needed no new idea.

REP55's proof is about labels given out in one pass. REP40's labels are others, so `Src.inner` repeats the device for any labels.

## 3. The examples

`unknown` is the definition `let x := free; x`, whose result nobody reads.

| Program | Bound, and that of the changed text | Nodes before and after | Ways of `true` | Shares before and after |
| --- | --- | --- | ---: | --- |
| a call of `unknown` | 3, 3 | 1, 3 | 1 | 0, **1** |
| one call, its result used twice: `x and x` | 3, 3 | 3, 3 | 1 | 1, **1** |
| two executions: `x and y` | 7, 7 | 3, 5 | 1 | 0, **1** |
| a call in a dead branch | 7, 7 | 1, 3 | 2 | 0, **2** |
| a call that nobody reads, and another | 7, 7 | 1, 3 | 2 | 0, **2** |
| a call on both sides of an alternative | 7, **15** | 3, 7 | 4 | 0, **4** |
| `x and y` of two calls of `x and y` | 31, 31 | 7, 9 | 1 | 0, **1** |

* **Sharing against repeating.** One call has 1 way of 2, two executions have 1 way of 4.
* **The bound must be taken before the change.** The match hides the alternatives at the head, so the bound of the changed text is 15 where 7 suffice, and 6 don't.

## 4. Names and worlds

Each run has the right count in the world with its own names. The call at the place 5 names its draw `[0, 5]`, and the one-pass labels name it `[0]`. **In the other world one way counts as two** (`wrong_world`), because the answer seems to leave the draw open. The types don't exclude this.

**One place for two calls** is refused by the freshness check. Without the check the two calls are one call, and 1 of 4 ways becomes 1 of 2 (`one_place`).

## 5. Where it stops

* **The demand needs fuel** (`no_fuel`). At fuel 0 the path is cut, and the budget flag doesn't tell.
* **A budget that was observed isn't enough** (`observed`). Three nodes finish `x and y`, and five are needed with the demand.
* **A demand inside the definitions isn't enough** (`misplaced`). The caller can still return a bit of its own.
* **REP56's limits stay:** no arguments, no recursion, bits, one round. For REP40's names there is one definition, and it makes no calls.
* **Nothing about the generator**, which doesn't add the match. REP67 looks at one generated query.
* **Trusted:** Lean's kernel, and `Body.outcomes` and `Call.outcomes` as the meanings of the sources.

**Surprises:** none.

I propose no change to the library.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,567 jobs), `lake build --no-build --wfail`, `lake test` (43,257 declarations audited), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP64Calls
```

Both modules are registered as examples, by their own entry files. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed. The tests have no generated queries, so there are no new pin files.
