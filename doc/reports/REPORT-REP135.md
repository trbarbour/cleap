# Report: step REP135 (a call with a shared argument)

28 December 2026 · Claude for Timothy Barbour · Brief REP135 of the work packages after #1201 (`TASK-LEAN-AFTER-1201.md`, #1258) · Base `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7` (`main` with #1257) · Lean 4.36.0 · New modules `Cleap/Bridge/REP135Shared.lean` and `Cleap/Bridge/REP135Read.lean` · Tests `Cleap/Tests/REP135Queries.lean` and `Cleap/Tests/REP135Client.lean` · Trace [REP135](../trace/REP135.md)

## 1. Answer

**The substitution lemma holds.** The generator runs `f e` by giving the program of `f` the tree of `e`. That is the translation of the text `let x := e; body of f`, which is how `source%` reads the same call. So step REP125's judgements hold for callers that pass an argument, at every place, positive fuel and sufficient budget. A program makes the proof for generated callers. The generator and `source%` are unchanged.

| Question of the brief | Answer | Status |
| --- | --- | --- |
| The substitution lemma | `shared_trans`, for any body with one input, any argument, fuel and names. As a rule for generated terms: `Written.apply` | proved |
| An argument used twice | `usedTwice`: one draw, 1 and 1 | proved, and run |
| An argument that is ignored | `unused`: 2 and 0. The draw counts although the program never asks for it | proved, and run |
| An argument beside a fresh draw of the callee | `beside`: two draws, 1 and 3 | proved, and run |
| One result used twice against two calls | 1 of 4 against 1 of 8, or 1 of 16 with an argument each | proved (`oneCall_judged`, `twoCalls_judged`, `twoArguments_judged`, `not_mixed`) |
| Label collisions | No proof can give two numbers one place, and step REP125's check refuses such a map | proved (`collision_refused`, `lay_beside`) |
| One private generated caller | twelve, with up to two layers of calls | proofs made by a program, checked by the kernel |

**Axioms:** `propext` and `Quot.sound` at most, pinned.

**One surprise.** If the whole body of a definition is a match on its input, the generator spends one unit of fuel when the input is unknown. The branches then run with less fuel than those of the text. Section 4 says when that matters.

## 2. How the proof is built

I considered two designs.

1. **Extend step REP125's text with calls** by a call with an argument. That needs a second copy of its language, of the map of places, and of the three inductions over them.
2. **State one relation between a generated term and the longer text**, and prove one rule for each construct.

I chose the second. `Written n s t r env l k k'` says that the term `t` is the translation of the text `r` under all names that put the numbers of `r` at the places `l`. It also says that no place occurs twice, and that the caller's numbers go from `k` to `k'`. The longer text is what `source%` reads, so no other text is needed. Each rule is short, and calls are two rules among the others:

* **`Written.call`**: no argument. The definition runs at `k :: s`.
* **`Written.use`**: the argument is a variable of the caller. The definition gets its tree as it is. Its own draws are at `k :: s`, whatever names that tree has.
* `Written.apply`: any argument, from `Written.use` and the rule for `let`.

`Takes` is the statement for a definition with one input: it follows its text **for every tree**. So a definition is proved once, and each call uses that proof. Definitions that pass their input on to others need nothing more.

`stands` gives step REP125's `Stands`, and from there `Stands.judge`, `Stands.fueled` and `Stands.enough` apply as they are.

## 3. Exact counts

| Query | What it does | Places at the root | `true` and `false` |
| --- | --- | --- | --- |
| `usedTwice` | `let a := bit; twice a` | `[0,0]` | 1 and 1 |
| `unused` | `let a := bit; ignore a` | `[0,0]` | 2 and 0 |
| `beside` | `let a := bit; fresh a` | `[0,0]`, `[0,1]` | 1 and 3 |
| `oneCall` | `u := fresh a`, and `u` is read twice | `[0,0]`, `[0,1]` | 1 and 3 |
| `twoCalls` | `u := fresh a`, `v := fresh a` | `[0,0]`, `[0,1]`, `[0,2]` | 1 and 7 |
| `twoArguments` | `u := fresh a`, `v := fresh b` | four places | 1 and 15 |
| `direct` | `twice bit`, without a `let` | `[0,0]` | 1 and 1 |
| `nested` | `flip (fresh (flip bit))` | `[0,0]`, `[0,1]` | 3 and 1 |
| `matched` | the argument is a match on an unknown | `[0]`, `[0,1]`, `[0,2]` | 3 and 5 |
| `known` | the argument is known in a branch | `[0]`, `[0,1]` | 1 and 3 |
| `layers` | `deep` passes its input on to `fresh` twice and to `flip` | `[0]`, `[0,0,1]`, `[0,1,1]`, `[0,2]` | 1 and 15 |

`fresh x` is true if `x` and a draw of its own are. The counts are theorems for every place, every positive fuel and every budget from the node bound on. I also ran the client for five of them.

The twelfth caller is `withArgument`, the call that step REP125 refused.

## 4. A definition that is its own match

For `flip x := match x with …` the generator makes no separate match. `flip` calls itself on both values of an unknown, with one unit of fuel less.

* **If no branch uses the fuel**, the definition is the match of the text (`ownMatch`, `Written.own`). That covers `flip`, and `maybe`, which has a draw in a branch.
* **Otherwise the statement is false.** `late` matches again in a branch. At fuel 1 and with an unknown for its input, the generated program is cut and the text isn't (`late_differs`). The program refuses it and says what to do.
* **A name for the input is enough**: `let z := x; match z with …` is in the fragment (`named_takes`).

No count is wrong for that reason. The client reports the cut at fuel 1, and at fuel 2 it has the right numbers, 1 and 3 (`late_counts`).

## 5. Controls

| Control | Result |
| --- | --- |
| `oneCall` with the text of `twoCalls`, and the other way round | false (`not_mixed`). The program refuses the first with a message |
| `beside` with the text of `usedTwice` | refused with a message |
| The draw of `fresh` with the name of the argument's draw | no `Written`, refused by `lay`. Counted all the same, it would be `exact` with 1 and 1 instead of 1 and 3 |
| `twoCalls` with a budget of 4 | `bounds` |
| Two inputs, a result that isn't a bit, a draw below `<\|>` in a caller | refused by name |
| Calls without arguments: `three` of step REP125 | the same text and places as there |

## 6. What is not claimed

* **One input, which is a bit**, and a bit as result. A definition with two inputs is refused.
* No recursion.
* The fragment is that of step REP76 otherwise: no draw below `<|>` or `=:=`, and none in both branches of a match.
* An argument that is ignored still counts, because `source%` counts it. The brief asks for exact counts of that text. The program itself returns after one node.

## 7. First unmet obligation

**Two inputs.** `source%` binds the arguments one after the other, and reads each in the scope of those before it. `Written.use` would take a map from the inputs to variables of the caller, in place of one variable. I expect no new difficulty in the proof, but I haven't done it. After that comes a match whose branches need fuel in a definition that is its own match. That needs a statement with two fuels.

I recommend no change to the generator, a command or a default.

## 8. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP135Client
```

**Shared files changed:** none. The four modules are registered as examples, each by a file of its own. The queries have pins of their own. No production, CI, command or policy change.
