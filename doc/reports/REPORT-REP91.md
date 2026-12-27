# Report: step REP91 (one count for a generated query, from its text to its typed world)

26 December 2026 · Claude for Timothy Barbour · Brief [REP91](../TASK-LEAN-AFTER-928.md) (PR 976) · Base `99c108b0` (PR 970), which has [REP76](REPORT-REP76.md) and [REP77](REPORT-REP77.md) · Lean 4.36.0 · New module `Cleap/Bridge/REP91Join.lean` · Tests `Cleap/Tests/REP91Queries.lean`, `Cleap/Tests/REP91Client.lean` · Trace [REP91](../trace/REP91.md)

## 1. Answer

**Yes, the two steps connect, for one round at the root with positive fuel.** REP76 proves that a generated query is the translation of its own text. REP77 derives a typed world from a text of another language and refuses any other world. Both now speak of the same `@[logic]` query:

* **The client** `countQuery` takes the generated program, its text as `source%` reads it, and a list of unknowns. It checks the list against the text, and then searches the generated program.
* **`countQuery_exact`:** with the agreement proof that `agreement%` makes, an accepted count that says `exact` is the number of ways of the text **as the user wrote it**. No premise speaks of a path, a type or a world.
* **The worlds correspond** (`joined_world`): the same names in the same order, each with the number of values of its type.

**Axioms.** `propext` and `Quot.sound` at most, pinned.

## 2. The shared fragment

`opened` translates a text of REP76's language into REP77's, or says `none`:

* first any number of `let x : Bool := free`, used or not;
* then matches on these unknowns, `x =:= y` between two of them, `&>`, and the results `true` and `false`;
* a match may be on a whole text, as in `match ((x =:= y) &> y) with …`. REP77 matches only on names, so this becomes one tree of matches (`test_test`: the runtime's terms are equal, at every fuel).

Outside are **a coin** `false <|> true`, **a value in an equality** `x =:= true`, and **a name for a result**. REP76 counts all three, and REP77's language can't say them (`not_shared`).

## 3. What agrees, and how exactly

| | REP76 | REP77 | Relation |
| --- | --- | --- | --- |
| Term | names guards by the supply | names every guard by the root | **not equal**; every probe gives the same (`opened_probe`) |
| Search | generated query, fuel `n + 1` | typed text, no fuel | equal: answers, flags, nodes, at every budget (`joined_search`) |
| REP69's client | | | equal in every world, with its costs (`joined_client`) |
| Variables | the last unknown is 0 | the first unknown is 0 | reversed by `names` |
| World at the root | `[k]` with 2 alternatives | `[k]` with the type of a bit | equal after `flat` (`joined_world`) |
| Count of the text | draws in all branches | inputs | equal (`joined_ways`) |

I also considered relating the two worlds and counts through REP24's and REP51's theorems about assignments. That needs a relation between two kinds of assignment. Equal probes are simpler, and they give the whole reply and not only the count.

## 4. Where the two steps don't fit

1. **Fuel 0 is the first.** REP77's text has no fuel. Without fuel the runtime cuts the match on `x`, nothing waits, and REP69's client **calls 0 and 0 exact**, where 5 and 1 are right (`no_fuel`). The raw flag for the fuel is set. So `countQuery` runs at the fuel `n + 1`, and this round can't be asked for.
2. **Places other than the root.** REP76 counts at every place in the supply. REP77's names are paths of length one. For the query started at `[1]`, the root's world gives 16 and 8, called exact (`other_place`). The theorems here are for the root only.
3. **The reader.** An unread result has no typed text, so REP76's check `reads` is part of the translation here.

## 5. The controls

| Control | What the client says |
| --- | --- |
| `early`, a path that leaves two unknowns open | that answer counts 4; after three nodes 2 inputs wait, and the count isn't called exact (`early_path`) |
| An unknown left out, a stale name, another order, another type | refused, with the entry (`wrong_world`), at every fuel and budget (`idle_needed`) |
| The same lists without the check | 3 and 1, 1 and 1, 10 and 2, all called exact, where 5 and 1, or 2 and 2, are right (`believed`) |
| The last demand left out | refused, since nothing reads the result (`no_demand`) |
| The last demand asks for `true` only | accepted, 1 and 0 instead of 1 and 1, as its own text says (`other_demand`) |
| The program with the text of another demand | no agreement proof exists (`other_text`) |

## 6. What is not claimed

* **Exact is about one round.** The client says that no input is left to count. It doesn't say that the runtime visited every path. For bits the two coincide, since every type has a value (REP77's `counted_full`).
* **Bits only on the generated side.** REP76's fragment has no other type. So REP77's gain, stopping early below an empty type, can't appear here.
* **The agreement proof is a premise.** `countQuery` itself can't check that text and program belong together. The proof does it.
* **First unmet obligation:** texts with names for results and values in equalities. A name could be replaced by its text if that text makes no draw. A value in an equality needs a new form in REP77's language, and the brief excludes that.
* **Trusted:** Lean's kernel, `source%` as the reader of the query, and the meaning of the text.

**Surprise:** the exact flag at fuel 0. It is right about the term that was searched and wrong about the query. A client that offers REP69's `exact` to a user must also look at the flag for the fuel, or start at fuel 1.

I propose no change to the library.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail` (2,787 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 87,801 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check` and `import-bounds.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP91Client
```

The three modules are registered as examples, by their own entry files. The generated queries have pins of their own under `Audit/pins`. No line in `CleapTests.lean`, and no library module, command, setting or CI file changed.
