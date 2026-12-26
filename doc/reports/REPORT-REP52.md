# Report: step REP52 (two rerun tests decide one bit)

26 December 2026 · Claude for Timothy Barbour · Brief [REP52](../TASK-LEAN-AFTER-726.md) · Base `68857cce` (`main` with #749, step REP42) · Lean 4.36.0 · New modules `Cleap/Bridge/REP52Early.lean`, `REP52Reruns.lean`, `REP52Decide.lean` · Tests `Cleap/Tests/REP52Reruns.lean` · Search `scripts/rep52/reruns.py` · Trace [REP52](../trace/REP52.md)

## 1. Answer

**Yes. The conjecture of step REP42 is a theorem** (`two_tests`). A closed program `d` gives the shared environment `x` one bit, and a piece `e` gives a bit and may read `x`. Two tests decide whether any client can tell two such pieces apart:

```text
rerun:   let x := d; let code y := e; (y(), y())    the piece runs twice
(y, x):  let x := d; let y := e;      (y, x)        the result, then x
```

If two pieces agree in both, they agree under **every** client, whether it shares the result or runs the piece at each use. The converse is immediate.

**Which sets of tests are enough** (`which`). Take the four tests `rerun`, `y`, `(x, y)` and `(y, x)`. A set of them decides every client, for all environments and pieces, exactly if it has `(y, x)` and beside it either `rerun` or both `y` and `(x, y)`. So there are two least sets: the three shared tests of step REP18, and the two of this step.

**Axioms.** `propext` and `Quot.sound` at most, pinned for five headline theorems. No earlier procedure was changed.

## 2. The controls

All are checked by the kernel. The first two were known from steps REP18, REP21 and REP42 and were recovered first.

| Agree in | Told apart by | Pieces | Theorem |
| --- | --- | --- | --- |
| `rerun`, `y`, `(x, y)` | `(y, x)` | a coin tossed before `x`, and after it | `rerun_and_two` |
| `(y, x)`, `(x, y)` | `y`, `rerun` | ask for `x` and give `false`; give `false` | `neither_alone` |
| `rerun`, branches of unequal length | `(y, x)` | one or two tosses of its own; ask for `x`, which has two to four | `lopsided` |
| three runs | `(y, x)` | as in the first row | `thrice_misses` |

**Unequal lengths.** In `lopsided` two runs give the same log whichever branches are taken, though the first run ends after two tosses in one program and after four in the other. So two runs don't show where the first one ends, and the proof can't assume it.

**Private and shared choices.** `mixed` is the use of the theorem: a piece that tosses a coin of its own if `x` is `true`, and a version of it that binds the coin before it reads `x`. Two finite checks settle all clients. If the coin is really tossed before `x` is read, both tests see it (`misplaced`). `own_or_shared`: `x`, and a coin of its own.

## 3. Why

**What each test leaves open.** `(y, x)` doesn't show where the result ends: its last toss may be the piece's, or the first of `x`. `rerun` doesn't show where the first run ends. The danger is therefore a piece that ends its run early, while the other still tosses.

**Early ends can't happen** (`early`). Suppose both tests agree, and after some alternatives the second piece has ended its run without having asked for `x`, while the first still waits.

1. By `(y, x)`, the rest of the first piece's run and then `x` look like `x` alone. So wherever the first piece ends from here, the choices that it met are choices of `x`, and it has asked for `x`.
2. The first piece has left: the rest of its run, and a second run with `x` known. By (1) that costs, on average, as much as `x` and then a run.
3. The second piece has left only its second run. A run costs no more than `x` and then a run. It costs as much only if every run asks for `x`, and the second piece has just made one that doesn't.
4. By `rerun` the two rests cost the same. Contradiction.

"Costs" is the average number of tosses over all alternatives, the weighted count `cost` of step REP32. **The conditioning is explicit**: both averages are taken from the same point, the map of the choices that the first run has made (`mid`), and `run_far` says that a run started there goes as one started with nothing. An average over whole runs would not do, because a difference in one branch could cancel one in another.

**The rest** (`ends`, `Tests.y`, `Tests.xy`). So both pieces end their runs at the same time, with the same result, and both have asked for `x` or neither has. That is agreement in `y`. For `(x, y)`: if a run asks for `x` at all, then for each value that `x` can have there is a run that finds it, and the second run after it is a run with `x` known. If no run asks for `x`, knowing it changes nothing.

Then all three tests of step REP18 hold, and steps REP18 and REP42 give every client.

## 4. The first obstruction

`rerun` and `(y, x)` number the choices of the piece differently, because one program runs it and the other binds it. The theorem compares trees in one numbering. `sees_of` moves each client into the numbering of the program that runs the piece twice; it needs only that the places agree on the choices that are met. The client that shares the result goes through `packed_agree` and `shared_once` of step REP18.

## 5. Three runs, and what stays open

Three runs alone aren't enough (`thrice_misses`). The search **observes**, and I haven't proved:

* Three runs imply `y`, `(x, y)` and `rerun`, and so three runs with `(y, x)` decide every client.
* `rerun` with `y` implies `(x, y)`. Without `(y, x)` step 1 above has no counterpart.

The argument of section 3 seems to carry over to three runs **with** `(y, x)`. I haven't written that out, since it would replace a test by a longer one.

**Not covered.** An environment of more than one bit, where the orders of steps REP29 to REP43 remain the known tests; different environments on the two sides; results of other types; recursion, unknowns and failure, which the language doesn't have. As in step REP18 the theorems are about C6's language and its translation, not about the generator.

## 6. Checks

`scripts/rep52/reruns.py` reads programs as trees of coins and shares no code with Lean. It compares 2,954 pieces with at most four questions, and with `--large` 23,562 with at most five, in 10 environments, and confirms the statement of section 1 for all 16 sets. The pair that needs `(x, y)` is larger than these pieces and is added by hand.

On the base above, all with success: `lake build --wfail`, `lake build --no-build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the scripts `check-{owner-imports,source-deps,forbidden,guard-order,classical,compat,trace}.sh`, `gen-e3-company.py --check`, `import-bounds.py`, `value_readers.py`, and `scripts/rep52/reruns.py` in both sizes. The self-tests of the checks are left to CI.

```text
lake build Cleap.Tests.REP52Reruns
python3 scripts/rep52/reruns.py
```

**Shared files changed: none.** The four modules are registered as examples by `Audit/examples/*.entry`.
