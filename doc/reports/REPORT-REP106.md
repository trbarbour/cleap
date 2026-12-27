# Report: step REP106 (one layer of calls)

27 December 2026 · Claude for Timothy Barbour · Brief REP106 of the work packages after #1017 (`TASK-LEAN-AFTER-1017.md`, #1033) · Base `6e98e1c3dd945540de99df884d82dddcf21c889b` (#1021) · Lean 4.36.0 · New module `Cleap/Bridge/REP106Calls.lean` · Tests `Cleap/Tests/REP106Queries.lean`, `Cleap/Tests/REP106Client.lean` · Trace [REP106](../trace/REP106.md)

## 1. Answer

**A query that calls others behaves as its text with the calls written out, but under other names.** With the names translated, the two terms are equal at every fuel and every place. Any positive fuel is enough.

| Question of the brief | Answer | Status |
| --- | --- | --- |
| A sufficient fuel | 1. If a call took `c` units of the caller's fuel, `1 + c` | proved (`called_enough`) |
| Are the names preserved? | **No**: already one draw in the definition has another name. The same for two calls and for one shared result | refuted (`names_differ`) |
| The transport | a list of places, computed from the texts, with no place twice | proved (`called_inline`, `paths_apart`) |
| The count of a generated query | the number of ways of the longer text, in the world with the translated names | proved (`Called.count`) |

**Axioms:** `propext` and `Quot.sound` at most, pinned. The generator, the reader, the library and its commands are unchanged.

## 2. How the generator makes a call

I read this off the generated programs, and `Called` proves it for seven of them.

* **Fuel.** The definition gets the caller's fuel unchanged. A call costs none.
* **Names.** The call takes one number `k` of the caller, at the place `s`. The definition draws at `0 :: k :: s`, `1 :: k :: s`, and so on.
* **A definition without a draw** gets no place, and its call takes no number, even if it can fail.

The reader `source%` does something else: it writes the calls out. In its text the draws have the numbers 0, 1, 2 of the caller.

| Caller | Places in the generated program, below `s` | In the longer text |
| --- | --- | --- |
| `one`: one call with one draw | `[0,0]` | `[0]` |
| `two`: two calls | `[0,0]`, `[0,1]` | `[0]`, `[1]` |
| `shared`: one call, its result used twice | `[0,0]` | `[0]` |
| `mix`: an unknown, a call with two draws, an unknown | `[0]`, `[0,1]`, `[1,1]`, `[2]` | `[0]`, `[1]`, `[2]`, `[3]` |
| `after`, `afterNever`: a call without a draw, an unknown | `[0]` | `[0]`, the same |

**Sharing is preserved.** Two calls have two names and one shared result has one, in both columns. So the translation is one to one.

## 3. The counts

Each holds at every place, every positive fuel and every budget from the bound on.

| Query | Bound | `true` | `false` | With the longer text's own names |
| --- | ---: | ---: | ---: | --- |
| `one` | 3 | 1 | 1 | 2 for each |
| `two` | 7 | 1 | 3 | 4 for `true` |
| `shared` | 3 | 1 | 1 | 2 for each |
| `mix` | 31 | 6 | 10 | 12 for `true` |

Running the search at the root gives the same counts (`runs`).

## 4. Where it stops

1. **The world condition comes first.** The world of step REP76, made from the text that `source%` reads, fits no caller whose definition draws. The search is right and its count is wrong (`other_names`). The world has to come from the caller, with its calls.
2. **The place is part of the names**, as step REP91 found. For `one` started at `[1]`, the root's world gives 2 for 1 (`other_place`).
3. **The reader condition** is that of step REP76, on the longer text. `pass` hands on the unknown of its definition unread. Agreement holds, `reads` refuses it, and the count would be 0 and 2, where 1 and 1 are right (`not_read`).
4. **Fuel 0** cuts the search in the definition, also if the caller has fuel (`fuel`).
5. **A second call for a shared result** is another program (`sharing`).

## 5. What is not claimed

* **One layer.** The definitions make no calls, take no input and are not recursive. With one more layer the places get longer by one number for each layer. I expect the same proof to work, and haven't done it.
* **Fuel for recursion.** `called_enough` rests on `trans_fuel`: without recursion the term is the same at each positive fuel. A recursive definition has no such bound, and nothing here suggests one.
* **The caller's proof is by hand**, two or three lines each. `agreement%` proves the definitions. It would have to learn one rule, the call, to do the callers.
* **Limits of the numbering** as in step REP76: a draw in at most one branch of a match, and none below `<|>` or `=:=`.

## 6. Recommendation

Keep the caller's calls visible to whatever counts its answers. **First unmet obligation:** a reader that gives the text with its calls, as a `Body`. Today `source%` has already written them out, so the seven bodies in the tests are written by hand. The kernel checks them against the program (`Called`) and against the reader's text (`texts`).

## 7. Reproduce

```sh
lake lean Cleap/Bridge/REP106Calls.lean
lake lean Cleap/Tests/REP106Client.lean
```
