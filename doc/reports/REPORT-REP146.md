# Report: step REP146 (two shared arguments)

28 December 2026 · Claude for Timothy Barbour · Brief REP146 of the work packages after #1258 (`TASK-LEAN-AFTER-1258.md`, #1314) · Base `be9e3a710e05983cd126d2d6187236abf04083e6` (`main` with #1312) · Lean 4.36.0 · New modules `Cleap/Bridge/REP146Inputs.lean` and `Cleap/Bridge/REP146Read.lean` · Tests `Cleap/Tests/REP146Queries.lean` and `Cleap/Tests/REP146Client.lean` · Trace [REP146](../trace/REP146.md)

## 1. Answer

**Step [REP135](REPORT-REP135.md)'s substitution holds for two inputs**, and for any number of them. The generator runs `f a b` with the trees of `a` and `b`. That is the translation of `let x := a; let y := b; body of f`, which is how `source%` reads the call. `b` is read in the scope of `x`. So the judgements hold for these callers, at every place, from a stated fuel and budget on. A program makes the proofs. The generator and `source%` are unchanged.

**The lemma with two fuels, which step REP135 left open, is proved as well.** No such lemma remains.

| Question of the brief | Answer | Status |
| --- | --- | --- |
| Two inputs in their binding order | `two_trans`, for any body, arguments, fuel and names. As a rule for generated terms: `Written.apply₂` | proved |
| A second expression that refers to an earlier binding | `opposite`: `and a (flip a)` is never true, 0 and 2 | proved, and run |
| An argument used twice | `same`: one draw, 1 and 1 | proved |
| Independent draws | `independent`, `direct`: two draws, 1 and 3 | proved |
| A draw local to the definition | `beside`: three draws, 1 and 7. `besideSame`: two draws, 1 and 3 | proved, and run |
| Judgement agreement with fuel and budget | `From.judge`, `From.fueled`, `From.enough` | proved, section 3 |
| Capture | the wrong scope gives 2 and 2 for 1 and 3 | checked by the kernel |
| Collision | no proof can give two numbers one place | proved, section 5 |

**Axioms:** `propext` and `Quot.sound` at most, pinned.

## 2. The rule for a call

`Written`, the relation of step REP135 between a generated term and the longer text, didn't have to change. One rule is new:

* **`Written.pass`**: a call whose arguments are variables of the caller. A map says which variable each input is. The definition gets their trees as they are, and its own draws are at the call's place, whatever the names in those trees. Step REP135's two rules, for no argument and for one, are cases of it.
* A call with other arguments is this rule under the rule for `let`, once for each argument. `Written.apply₂` says so for two. The second argument may use the first.

`Takes₂` is the statement for a definition with two inputs: it follows its text for all trees. The program `inputs%` proves the same for any number of inputs, and `three` is an example.

**The order matters in one place.** The reader counts the last input first. If the whole body of a definition is a match on an input, the generator's body takes that input last, wherever it stood. The rule for such a definition (`ownMatch₁`, `ownMatch₂`) therefore has the other inputs filled in already. `and` matches on its first input and `less` on its second.

## 3. Fuel and budget

`From q u need` says that the generated program `q` stands for the text `u` at every place and at every fuel from `need` on.

* `From q u 0` is step REP125's `Stands` (`from_zero`). All callers without the case of section 4 have it.
* `From.judge` is the judgement of the generated query itself at the fuel `n + 1 + m`, if `need` is `m + 1`.
* There `justified` is the same as `exact` (`From.fueled`), and it comes from the text's node bound on (`From.enough`).
* With less budget the answer is `bounds` (`judged_runs`).

## 4. The lemma with two fuels

If the whole body of a definition is a match on an input, the generated program runs a branch with its own fuel on a value, and with one unit less on an unknown. Step REP135 refused such a definition when a branch uses fuel.

* **`ownMatch₂`**: if each branch gives the same tree at `n` and at `n + 1`, the definition at `n + 1` is the match of the text.
* **`Written.branches`**: a term that follows one text at two positive fuels gives the same tree at both, because without recursion a text gives the same tree at every positive fuel (step REP106).
* So **one unit more than the branches need is enough**, and two at least (`Written.ownFuel`).

| Query | Least fuel | With one unit less |
| --- | --- | --- |
| `tooLate`: a branch matches again | 2 | the statement is false (`least`) |
| `latest`: a branch calls such a definition | 3 | the statement is false (`least`) |
| `tooLate` of step REP135, refused there | 2 | false (step REP135) |

The program computes the least fuel and states it. For these queries it is the least. In general it is only enough: a match on a known value spends nothing.

## 5. Capture and collision

* **Capture.** If the reader forgot that the first argument is bound when it reads the second one, `and b a` would become `and b b`: 2 and 2 for 1 and 3 (`captured_counts`).
* **The order of the arguments.** `ordered` and `swapped` differ only in it. Their counts are 1 and 3, against 0 and 4. Neither program stands for the other's text (`not_mixed`). In both, the caller's names are those of the inputs, the other way round.
* **Collision.** If the call takes the number of an argument, or both arguments take one number, two draws become one. The count would be `exact` all the same, but with 1 and 3 instead of 1 and 7 (`collapsed_counts`). `collision_refused` proves that no `Written` has such places.
* The program refuses the text of another caller, with a message.

## 6. Exact counts

| Query | What it does | Places at the root | `true` and `false` |
| --- | --- | --- | --- |
| `same` | `and a a` | `[0,0]` | 1 and 1 |
| `independent` | `and a b` | `[0,0]`, `[0,1]` | 1 and 3 |
| `direct` | `and bit bit`, without a `let` | `[0,0]`, `[0,1]` | 1 and 3 |
| `opposite` | `and a (flip a)` | `[0,0]` | 0 and 2 |
| `ordered` | `less y (and y x)` | `[0,0]`, `[0,1]` | 1 and 3 |
| `swapped` | `less (and y x) y` | `[0,0]`, `[0,1]` | 0 and 4 |
| `beside` | `fresh a b` | `[0,0]`, `[0,1]`, `[0,2]` | 1 and 7 |
| `besideSame` | `fresh a a` | `[0,0]`, `[0,1]` | 1 and 3 |
| `unread` | `again bit a`, whose first input is never read | `[0,0]`, `[0,1]` | 2 and 2 |
| `layers` | `deep` passes its inputs on in the other order | `[0]`, `[0,1]`, `[0,0,2]` | 1 and 7 |
| `threeArgs` | `three a bit a` | `[0,0]`, `[0,1]` | 1 and 3 |
| `tooLate`, `latest` | section 4 | three places each | 1 and 7 |

The counts are theorems for every place, every fuel from the least one on, and the node bound as budget. I also ran the client for four of them.

## 7. What is not claimed

* Inputs and results are bits, and there is no recursion.
* The fragment is that of step REP76 otherwise: no draw below `<|>` or `=:=`, and none in both branches of a match.
* An argument that is never read counts all the same, as in step REP135.

## 8. First unmet obligation

**A definition that calls itself.** `trans_fuel` holds because a text has no recursion, and both `Written.branches` and the text itself rest on that. With recursion each fuel has a text of its own.

I recommend no change to the generator, a command or a default.

## 9. Checks and reproduction

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP146Client
```

**Shared files changed:** none. The four modules are registered as examples, each by a file of its own. The queries have pins of their own. No production, CI, command or policy change.
