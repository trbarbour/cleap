# Report: step REP125 (a reader that keeps the calls)

27 December 2026 · Claude for Timothy Barbour · Brief REP125 of the work packages after #1147 (`TASK-LEAN-AFTER-1147.md`, #1203) · Base `087b1f369ed54d39dcb70968ec6951830119a4de` (`main` with #1199) · Lean 4.36.0 · New modules `Cleap/Bridge/REP125Layers.lean` and `Cleap/Bridge/REP125Read.lean` · Tests `Cleap/Tests/REP125Queries.lean` and `Cleap/Tests/REP125Client.lean` · Trace [REP125](../trace/REP125.md)

## 1. Answer

**A private reader keeps the call sites, and a program makes the proof that step REP116 needed by hand.** It works for any number of layers of calls. `source%` and the generator are unchanged.

| Question of the brief | Answer | Status |
| --- | --- | --- |
| Keep the call sites of a generated caller | `caller% q` gives its text with the calls in it | nine callers, seven of them the texts of step REP106 |
| Produce agreement | `called% q` proves step REP106's `Called` | nine callers, checked by the kernel |
| Discharge `callerJudge` | Its other premise is that `source%` reads the same text with the calls written out. That holds by computation | `judged_all`, `two_judged`, `shared_judged`, `mix_judged` |
| Two calls against one result used twice | Two texts, two sets of places, two counts. Neither text fits the other program | proved (`not_mixed`), and refused by the program |
| A path map that isn't injective | Refused by the check `lay` | proved (`lay_twice`) |
| A second layer | **Works, and so does a third.** One theorem covers any number | proved (`Stands.of`, `Stands.setting`), and made by `stands% q` |

**Axioms:** `propext` and `Quot.sound` at most, pinned.

## 2. The reader

1. The program takes the query's skeleton, which still has the calls, and puts a variable for each definition that is called.
2. The library's own reader reads the rest. So no second reader of matches or operators exists.
3. `bodyOf` turns the result into a text in which these variables are calls. It checks the generator's numbering as step REP76 does. A definition with draws counts as a draw there, because its call takes a number.
4. The generator puts the value of a variable in place of the variable below a match that read it. `Body.given` does the same and **never does it for a call**, since two calls are two draws.

The agreement proof follows the rules of step REP76, with one new rule for a call (`Sim.call`). The programs aren't trusted: a wrong text or proof fails in the kernel.

## 3. Any number of layers

Step REP116 is about one layer because the definitions there have their numbers as names. **A `Laid` text carries the place of each of its numbers.** A caller of laid texts is a laid text again: a call at the number `k` puts `k` behind each place of the definition (`Body.deep`). No place occurs twice (`deep_apart`), and step REP116's `setting_at` holds for any injective names. So the premises of step REP96 follow by one induction, without counting layers.

| Query | Layers | Places at the root | `true` and `false` |
| --- | --- | --- | --- |
| `two`: two calls of `bit` | 1 | `[0,0]`, `[0,1]` | 1 and 3 |
| `shared`: one call of `bit`, used twice | 1 | `[0,0]` | 1 and 1 |
| `twice`: two calls of `two` | 2 | `[0,0,0]`, `[0,1,0]`, `[0,0,1]`, `[0,1,1]` | 1 and 15 |
| `once`: one call of `two`, used twice | 2 | `[0,0,0]`, `[0,1,0]` | 1 and 3 |
| `depths`: `bit` directly and inside `shared` | 2 | `[0,0,0]`, `[1]`, `[0,2]` | 4 and 4 |
| `three`: calls `once` and `depths` | 3 | five places of length 2 to 4 | 4 and 28 |

The counts are theorems for every place, every positive fuel and every budget from the node bound on. I also ran the client for some of them.

## 4. Controls

| Control | Result |
| --- | --- |
| `two` with the text of `shared`, and the other way round | `called% … for` refuses, and the statement is false |
| The same place for both calls of `two` | `lay` refuses. Counted all the same, the query would be `exact` with 1 and 1, the numbers of `shared` |
| Too few places, or an empty one | refused |
| A second layer given to `called%` | refused, with a pointer to `stands%` |
| A call with an argument, or whose result isn't a bit | refused by name |
| A definition with a draw below `<\|>`, or in both branches of a match | refused, as step REP76 refuses the draw itself |
| `depths` at fuel 0 | `explored`, not `justified` |
| `three` with a budget of 5 | `bounds` |
| `pass`, whose result isn't read | the premise `reads` is false |

## 5. What is not claimed

* **Definitions without parameters**, and with a bit as result. So no recursion, because a recursive definition needs a parameter.
* The fragment is that of step REP76 otherwise.
* I have no general theorem that `source%` and `caller%` agree. Each client gets that equation by computation.
* A definition called from several places is read again in each definition that calls it. For queries of this size that costs nothing noticeable. I didn't measure it for large graphs of calls.

## 6. First unmet obligation

**A call with an argument.** The text of the definition then has a free variable, and its value is a tree of the caller, not a bit. `Body.call` has no place for it, `Raw.inline` would have to substitute an expression by a shared `let`, and the names of the definition's draws would stand beside those of the argument. Step REP76 already reads a query with one input, and the place map doesn't change. So the missing lemma is the one for substitution: a text with one input, translated with a tree for it, is the translation of the `let` with that tree's text.

I recommend no change to the generator, a command or a default.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP125Client
```

**Shared files changed:** none. The four modules are registered as examples, each by a file of its own. The queries have pins of their own. No production, CI, command or policy change.
