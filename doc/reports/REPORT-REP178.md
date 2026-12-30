# Report: step REP178 (joined matches and their callers)

30 December 2026 · Claude for Timothy Barbour · Brief REP178 of the work packages after #1440 (`TASK-LEAN-AFTER-1440.md`, #1508) · Base `9af8c3685439b64c221a5cb0a1358998bd9e1d58` (`main` with #1504), which has [REP166](REPORT-REP166.md) (#1463) and [REP167](REPORT-REP167.md) (#1465) · Lean 4.36.0 · New module `Cleap/Bridge/REP178Joined.lean` · Tests `Cleap/Tests/REP178Queries.lean` and `Cleap/Tests/REP178Client.lean` · Trace [REP178](../trace/REP178.md)

## 1. Answer

**Joined matches now have a text and an agreement proof, both from the definition alone.** Steps REP166 and REP167 had stopped there.

* **`joined% f`** reads the text of a definition with matches on bits and pairs, nested to any depth. **`joined_agreement% f`** proves that the generated program is this text, at every fuel and for all trees as arguments. It does so for eleven definitions.
* **Fusion does change the rule.** Each joined level that opens an unknown costs one unit of fuel. The smallest joined match needs fuel 2, and the same two matches kept apart need fuel 1. **The first divergence is at fuel 1, on an unknown pair** (`hole_rule`, `tables`). On an opened pair the two are equal at every fuel (`opened_same`).
* **The recursive caller that step REP167 could read and not prove is proved** (`calling_follows`).
* **Its rule has a limit, and past it the text of step REP167 is wrong.** If the called definition has a match in a branch, that match has one unit less than the text says (`callingDeep_fails`).

**Axioms.** `propext` and `Quot.sound` at most, pinned. The reader isn't trusted: the kernel checks its proof.

## 2. The rule

The text has two fuels: what the joined match has left, and what its caller had. `enter` begins a match with all the fuel that is there. `leave` goes back to the caller's fuel.

| Where a match stands | Its fuel |
| --- | --- |
| Right below the match on its pair (joined) | the rest |
| In a branch | the rest |
| Behind a `let`, in a definition that begins with a match | the rest |
| Behind a `let`, inside a match that itself stands behind a `let` | all of the caller's |

The last line holds because a match behind a `let` gets the ends of its branches from outside. A definition that begins with a match has its branches inside.

**The proof needs no induction on the fuel.** A level is one unit of fuel, five equations of the generator, which hold by `rfl`, and a proof for each branch. So the names of the generator's auxiliary programs aren't needed.

## 3. The comparisons

The table gives the need that the text computes (`needs`). From it on nothing is cut (`run_whole`). The last column says how many of the four pairs of bits have their right answer at the fuels 0 to 4. All others are cut, and none is wrong (`tables`).

| Definition | Difference from `joined` | Need | Right answers |
| --- | --- | --- | --- |
| `joined` | | 2 | 0, 0, 4, 4, 4 |
| `lead` | a `let` in front | 2 | 0, 0, 4, 4, 4 |
| `between` | a `let` between the levels | 2 | 0, 0, 4, 4, 4 |
| `apart` | both | 1 | 0, 4, 4, 4, 4 |
| `second` | the other component | 2 | 0, 0, 4, 4, 4 |
| `branch` | one more match, in a branch | 3 | 0, 0, 2, 4, 4 |
| `leadBranch` | the same, with a `let` in front | 3 | 0, 0, 2, 4, 4 |
| `twiceLet` | the same, with a `let` in front of the inner match too | 2 | 0, 0, 4, 4, 4 |
| `threefold` | **an extra nested level** | 3 | 0, 0, 0, 8, 8 of 8 |

**A leading `let` alone doesn't separate the levels.** Step REP167 named it as a way around. That is right for one match, and not for two joined ones.

## 4. Callers

**A query that draws the pair** has the text of the definition it calls, at the drawn pair (`anyJoined_agrees`), and is whole from fuel 2 on (`anyJoined_whole`).

**A recursive caller.** `calling` contains `direct b (calling k b)`, and `direct` is one match on its parameter. Its branches use no fuel, so the call is an ordinary match (`called_ref`), and `writes_called` gives the missing rule for the text of step REP157. The proof of `calling` is written by hand with this rule. `recursion_agreement%` still refuses it.

**Where the rule fails.** `deep` has a second match in a branch. For the number 1, an unknown `b` and all bits `true`:

| Fuel | 0 | 1 | 2 | 3 |
| --- | --- | --- | --- | --- |
| `callingDeep` | cut | **cut** | `true` | `true` |
| The text that `recursion%` reads | cut | **`true`** | `true` | `true` |

So `recursion%` reads a text there that the program doesn't follow. Its refusal to prove agreement was right.

## 5. What is refused

| Request | Reason in the message |
| --- | --- |
| `joined` with the text of `second` | **the mismatched component**: the text has a match on a bit where the program is still in front of the other one |
| `joined` with the text of `apart`, `branch` with that of `twiceLet` | the end of a match, where the program goes on with less fuel |
| `joined` with the text of `threefold` | different parameters |
| `other` | a called definition |
| `again` | a match on a bit that is known there |
| `number` | a parameter that isn't made of bits and pairs |
| `anyJoined` | a draw |
| `nothing` | no definition |

`joined` with the text of `lead` is accepted, and that is right. Their branches use no fuel, so the texts are equal as programs.

## 6. What is not claimed

* The fragment is matches on bits and pairs. Draws, equalities and calls belong to the texts of steps REP156 and REP157.
* That the reader reads all of the fragment isn't proved. Where it fails, it fails with a message.
* That `need` is the least fuel is shown in the tests, for the definitions of section 3, and isn't proved in general.
* **First unmet obligation:** a text of step REP157 with this step's two fuels, so that `recursion%` gives a called match in a branch its true fuel. Then `callingDeep` could be proved too.

I propose no change to the library.

## 7. Checks and reproduction

On the base above, all with success: `lake build --wfail` (3,928 jobs), `lake build --no-build --wfail`, `lake test` (rule R9 checked 114,461 declarations), `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests are left to CI.

```text
lake build Cleap.Tests.REP178Client
```

The three modules are registered as examples, by their own entry files. The generated queries have pins of their own under `Audit/pins`. No library module, command, setting or CI file changed.
