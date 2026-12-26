# Report: step REP49 (two pieces, each in an environment of its own)

26 December 2026 · Claude for Timothy Barbour · Brief [REP49](../TASK-LEAN-AFTER-726.md) · Base `68857cce` (`main` with REP42, #749) · Lean 4.36.0 · New modules `Cleap/Bridge/REP49Pad.lean`, `REP49Uses.lean` · Tests `Cleap/Tests/REP49Envs.lean` · Trace [REP49](../trace/REP49.md)

## 1. Answer

Two programs each have an environment `x` and a piece that may read it. A client sees `x`, and either shares the result or runs the piece at each use.

```text
shared:  let x := d;  let y := e;       client(x, y)      against   let x := d';  let y := e';       client(x, y)
rerun:   let x := d;  let code y := e;  client(x, y())    against   let x := d';  let code y := e';  client(x, y())
```

1. **Yes: agreement for every client that shares the result implies agreement for every client that runs the piece again, with any number of runs. The converse holds too** (`envs_iff`). It holds for an environment and a result of **any type**. There is no separating pair.
2. **Finitely many tests decide** (`envs_tests`): the orders in which the fields of `x` and the result can be asked for.
3. **For one bit beside one bit there are four tests: `x` alone, `y`, `(x, y)` and `(y, x)`** (`envs_bits_iff`). With a common environment the first can't fail, so REP18 and REP21 needed only the other three.
4. **All four are needed**, even if only the client with two runs matters (`four_needed`).

**Axioms.** `propext` and `Quot.sound` at most, pinned for six headline theorems. No earlier procedure was changed.

## 2. Why `x` alone must be tested

In one program `x` is `true`, and the piece tosses a coin, drops it and gives `true`. In the other `x` tosses that coin and is `true`, and the piece reads `x`.

| Client | first program | second program |
| --- | --- | --- |
| `y`, `(x, y)`, `(y, x)` | one toss | one toss |
| `x` alone | none | **one toss** |
| `(y(), y())` | **two tosses** | one toss |

So the three tests of a common environment would accept a pair that two runs tell apart (`needs_x`, `x_needed_by_runs`). The coordinator found this pair by a search before the step began. The search found no counterexample to the four tests, and the theorem says that there is none.

## 3. The cases of the brief

| Case | Outcome | Name |
| --- | --- | --- |
| a constant field, given in two ways; one piece reads it, the other doesn't | no client sees a difference | `constant_field` |
| a coin that the piece shares with `x`, in two environments | no client sees a difference | `shared_or_own` |
| that against a coin of the piece's own | `x` and `y` alone agree; `(x, y)` and two runs differ | `shared_or_own` |
| two tosses for `x`, asked for in either order, with different numbers | no client sees a difference | `swapped_unseen` |
| the same program used in two ways | the two ways differ; the program agrees with itself in another environment | `use_modes` |
| a client that runs the piece once and keeps the result | sees what the shared result shows | `run_once`, `run_once_shared` |

**The clients must see `x`** (`hidden_x`). Take a coin for `x`, and compare the piece `x` with a coin of its own. All clients that share the result and never ask for `x` agree, and two runs tell the pieces apart.

## 4. The proof

It is REP42's argument, with two additions.

1. **Numbers.** A choice is named by its place in the program's text. Two environments of different length move the client's choices to different names, and runs can't be compared name by name. `pad d j` puts an unused program beside `d`. No client tells `pad d j` from `d` (`pad_agree`). Each environment gets the other one as padding, and then both use equally many numbers.
2. **The start.** With a common environment nothing had to be shown about `x` before the first run. Here the clients that ask for `x` alone show that the two environments are alike (`env_start`).

From there the invariant is kept as in REP42: both environments, and each run done or still to come, stay alike whatever the client does (`Kept₂`). After a run of the first piece, the second program meets a state that its own environment could have reached by demands of its fields.

**What is used of REP42.** The brief asks not to assume it. The proof uses its general lemmas about states (`Alike`, `run_reach`, `both_env`) and not its theorem `uses_iff`. That theorem is the case `d = d'` of this one. REP42 is in `main` at the base of this branch.

## 5. Limits

* The list of `envs_tests` is finite and not the least. For several fields the reductions of REP29 to REP43 are proved for a common environment. Whether they hold for two isn't settled here. Tests that don't ask for the result come in addition.
* As in REP18 the theorems are about C6's language and its translation, not about the generator. That language has no recursion, unknowns or failure.

## 6. Checks

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py` and `value_readers.py`. The self-tests of the checks are left to CI.

```text
lake build Cleap.Tests.REP49Envs
```

**Shared files changed: none.** The three modules are registered as examples by `Audit/examples/*.entry`.
