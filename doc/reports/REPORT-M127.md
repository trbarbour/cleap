# Step M127: interruption at the declaration boundary

Brief: `doc/TASK-LEAN-AFTER-1017.md`, M127 (PR 1033). Base: 6e98e1c3dd945540de99df884d82dddcf21c889b. `Atomic.atomically`, the commands and Lean are as they were. No command uses what is new here.

## 1. Result

**`atomically` puts the environment back after an error, but not after an interruption.** Lean's `catch` lets an interruption through. In an editor nobody notices: Lean starts no further command after one. A program that catches the interruption
and goes on does notice:

- **It can see a theorem that no kernel has accepted, even a false one.** `Environment.find?`, `#check` and `#print axioms` list it, the last without any axiom. The kernel doesn't know it, so every proof that uses it is refused, and it isn't written to
  the module's file. Nothing false can be proved this way. But a program that asks only the elaborator is told something false.
- **It can keep half of a generator's work**, such as a definition that no record names. That half does reach the file.
- **The same request then fails**, since its names are taken.

**`isolated` prevents all of this.** It runs the work on a copy of the state and writes the state back only at success. It has no `catch`, so the interruption goes on, and nothing to put back. In 80 runs, four commands of the tree interrupted at 20 moments each,
nothing was left and the same request then gave exactly what it gives undisturbed. Without it 77 of 80 runs left something.

**No code of the tree goes on after an interruption today**, so nothing here needs a repair. A step that gives a part of its work a token of its own should use `isolated`.

## 2. Five points

A small generator adds a definition, records it, adds a theorem and records it, all under `atomically`. The caller catches everything and goes on. The table is for the generator as one `CoreM` computation (`M127Tests`, "Without the boundary").

| The token is set | Definition | Theorem | Records | The same request |
| --- | --- | --- | --- | --- |
| at the start | | | | works |
| after the definition is added, before it is recorded | stays | | **none** | fails |
| while the kernel checks the theorem | stays | **listed as a theorem, unknown to the kernel** | the definition's | fails |
| after the kernel has rejected a wrong theorem | stays | **listed as a theorem, an axiom for the kernel** | the definition's | fails |
| after everything, before the return | stays | stays | all | fails |
| any of these, with `isolated` | | | | works, same result |

As a command of several steps it depends on the lift. An interrupted `liftCoreM` drops what its own step did, an interrupted `liftTermElabM` keeps it. Both keep the steps before. The public commands use `liftTermElabM`.

**Why a theorem is listed.** `addDecl` enters the theorem for the elaborator before the kernel's check, so that others needn't wait for it. If the check is rejected, Lean adds an axiom of the same name for the kernel. If the check is interrupted, that axiom's own check is
interrupted too, and the kernel has nothing.

**For wrong evidence this reads badly.** Interrupted in its check, `#logic_neg_confirm`'s auxiliary theorem is listed as `confirmAny … (lines 2) = true`, and `wrong_evidence` proves that it is `false` (`landed`).

**A correction to M116.** Its tests count the constants after an interruption and find none. They count the kernel's constants. The theorem that only the elaborator lists isn't among them. Step E8's `exported` counts the same way.

## 3. The boundary

```
def isolated x := fun c s => do
  let own ← ST.mkRef (← s.get)
  let a ← x c own
  s.set (← own.get)
  return a
```

| Alternative | Why not |
| --- | --- |
| catch, put the environment back, throw on | the same effect, with a list of fields to put back that has to be right |
| leave it to Lean | fine as long as nobody goes on |

It works in `CoreM` and in `CommandElabM`. `Model` has the same function with the state as a value: a success is untouched (`isolated_ok`), an error goes on with the state from before (`isolated_error`), and a caller that catches it and goes on gets what it would get
without the failed attempt (`goes_on`). `bare_goes_on` shows that this fails without the boundary. The model is about `EStateM`. That `IO`'s reference cells behave like it is tested, not proved.

**Without an interruption nothing changes**: a success, an error and a logged error give the same with and without it (`same`).

**What it doesn't cover** (`limits`):

- The token stays set. A caller that goes on needs another one, or its next request is interrupted too.
- `IO.Ref`s outside the state, files, and tasks that the work started. `atomically` switches asynchronous elaboration off. The one reference of the tree that a proof changes and that outlives it, `proofScopeRef`, is put back by a `finally`, which does run.

## 4. What Lean itself does

`scripts/m127/Token.lean` and `Leak.lean`, compiled with `lean -o`:

| Interruption | The commands after it | The module's file has | Exit code, message |
| --- | --- | --- | --- |
| the command's own token is set | don't run | the definition added before it | 0, none |
| from a token that a part of the command had, let out | **run** | the definition added before it, and what follows | 0, none |
| the same through `isolated` | run | nothing of the interrupted part | 0, none |

**The second row is the trap.** An interruption that escapes from a token of one's own looks like nothing at all: no message, exit code 0, and half of the work in the file. Someone who uses such a token has to turn the interruption into a value or an error at that place.
The first row needs a program that sets the token. On the command line Lean itself doesn't.

## 5. Four commands of the tree

`scripts/m127/run.sh`: each command interrupted at 20 moments spread evenly over its time, with and without the boundary. The claim was fixed before (`PROTOCOL.md`).

| Command | Something left without the boundary | Among it a theorem that only the elaborator lists | The same request then fails, or gives something else | With `isolated`: any of these | ms without | ms with |
| --- | --: | --: | --: | --: | --: | --: |
| `@[logic] def` | 20 of 20 | 0 | 20 (19 fail) | 0 of 20 | 277 | 276 |
| `#logic_graph` | 19 of 20 | 0 | 17 (all fail) | 0 of 20 | 247 | 247 |
| `#logic_neg_table` | 20 of 20 | 1 | 20 (all fail) | 0 of 20 | 113 | 113 |
| `#logic_neg_confirm` | 18 of 20 | 15 | 15 (none fails) | 0 of 20 | 16.9 | 16.9 |

All 160 were interrupted, 1 ms late at the median and 48 ms at most. Times are medians of five on an idle machine: the boundary costs nothing that can be measured. "Something else" leaves out the counters for fresh names, which differ after nearly every interruption without
the boundary.

These are the numbers after Codex's review of PR 1045. Until then the runs looked only at what the repeated request left, not at whether it failed, so three failures of `#logic_neg_table` were missed. The limit of 5% for the cost was printed and not enforced. Both now count. The run before gave the same 77 of 80 and 0 of 80.

An earlier run, on a slower moment of the machine, gave the same picture: 65 of 68 interrupted runs without the boundary left something, and none of 80 runs with it. There 22 of the 160 finished before the interruption came.

## 6. What this suggests

1. **No change to `atomically` now.** If one is wanted, its rollback could use the copy. That is a change to every generator, and Tim's decision.
2. **A rule for later steps:** whoever gives a part of a command its own token puts `isolated` around it and doesn't let the interruption out. This matters for any limit in time, and for M116's harness if a command ever uses it.
3. Lean's listing of an unchecked theorem after an interrupted `addDecl` may be worth a note to its maintainers. That is Tim's decision too.

**First unmet obligation:** a proof about the real `isolated`. `IO` and its reference cells have no equations in Lean.

## 7. Checks

On 6e98e1c3, all exit 0: `lake build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the seven `scripts/check-*.sh`, `value_readers.py`, `import-bounds.py` and `scripts/m127/run.sh`. There is no Python here.
The model uses at most `propext` and `Quot.sound`. Left to CI: `scripts/test-checks.sh`.
