# Report: step REP56 (a node bound from the source when there are calls)

26 December 2026 · Claude for Timothy Barbour · Brief [REP56](../TASK-LEAN-AFTER-754.md) · Base `ebae4568` · Lean 4.36.0 · New module `Cleap/Bridge/REP56Nested.lean` · Tests `Cleap/Tests/REP56Depth.lean` · Trace [REP56](../trace/REP56.md)

## 1. Answer

**Yes, the bound can be computed from the texts, before any label exists.** [REP36](REPORT-REP36.md) computes a node budget for a program without calls. Here a program calls closed definitions over bits, and a definition may call earlier ones.

* **The budget is never exceeded** with at least `p.nodes ds` nodes (`Body.enough`). That holds at every fuel, not only at positive fuel, at every place in the supply and from every first label.
* **The count follows** with one more premise, the check on the source that the result is read, and positive fuel (`Body.count`).
* **The same bound holds for [REP40](REPORT-REP40.md)'s names**, which are made from the place of the call at run time (`Call.enough`). REP40's count then has no premise about the run (`Call.count_nodes`).

**The assumption on the depth is in the types.** `Body m Γ` is a text that can call the definitions 0 to `m - 1`. `Defs m` adds definitions one at a time, each over the ones before. So calls nest at most `m` deep, and recursion can't be written.

**Axioms.** `propext` and `Quot.sound` at most, pinned for the headline theorems.

## 2. How the bound is computed

Each definition gets one summary: the numbers of alternatives of its draws, and its bound as a function of what its surroundings may ask. A call uses the summary and isn't written out (`Body.cost`). The proofs do write the calls out, and show that the bound, the search term, the results and the check are those of the longer program.

A call costs no node and no fuel by itself. This is so in this model, where a call runs the definition's text at the same fuel. A generated definition that recurses spends fuel, and nothing here covers that.

| Program | Bound | Nodes visited |
| --- | ---: | ---: |
| One call of a coin, read twice | 3 | 3 |
| Two calls of a coin | 7 | 7 |
| A call in a dead branch | 3 | 1 |
| A call whose result nobody reads | 3 | 1 |
| Two calls of "two coins differ" | 31 | 31 |
| The same one level higher | 511 | not run |
| "Two coins differ" on both sides of an alternative | 15 | 15 |

* **Sharing against repeating** (`shared_two`). The argument that is shared draws once, and `x` never differs from itself. Two calls draw twice and differ in 2 of 4 ways.
* **Dead and unread calls** (`not_run`) are charged and not visited. Their draws still count in the source and in the world: 2 ways.
* **Nesting is expensive** (`levels`). If each level calls the one below twice, the draws double, and the bound is about squared. It is tight here, so that is the search and not the estimate.
* **A call at the head keeps the better sum** (`at_head`): 15, where all five draws on one path would need 63.

## 3. The first label after a call

A call takes as many labels as its definition has draws and equalities, those of inner calls included. The next draw gets the label after them (`Body.call_next`). The number depends on neither fuel nor names (`Body.next_eq`), so it is the same in a branch that isn't chosen.

| Called definition | Label of the next draw |
| --- | ---: |
| A coin | 1 |
| Two coins, by two calls | 2 |
| A bit that must equal `true` | 2, because the equality takes one |

**If a call hands back the label where it began** (`wrong_label`), the next draw is the call's own draw. The run isn't cut, and the count is 0 where 2 is right.

## 4. No cut, and still no count

A clear budget flag says that no path was lost to the budget, and nothing else. In each of these runs the budget sufficed, and the count is wrong:

* a call that hands back the wrong label (`wrong_label`);
* a definition with an unread result (`unread`), which the check on the source refuses;
* no fuel (`no_fuel`), where another flag tells.

## 5. What isn't proved

* **Definitions have no arguments.** An argument that is shared is written with `let` here. With arguments, a summary would also have to say which of them the definition asks.
* **No recursion.** The obstruction is that there would be no finite text to write out: the number of draws grows with the fuel, so no single number is enough for every fuel. For each fixed depth the definitions can be unrolled into `Defs`.
* **Not the least budget**, as in REP36.
* **Nothing about the generator.** `Body.trans` is this step's own one-pass translation, tied to REP35's.
* **Trusted:** Lean's kernel, and `Body.outcomes` as the meaning of the source. It says that every call draws anew.

**Surprises:** none. Writing the calls out was enough for every proof.

I propose no change to the library. The bound is meant for proofs and not as a command's default.

## 6. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,467 jobs), `lake build --no-build --wfail`, `lake test` (43,257 declarations audited), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP56Depth
```

Both modules are registered as examples, by their own entry files. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed. The tests have no generated queries, so there are no new pin files.
