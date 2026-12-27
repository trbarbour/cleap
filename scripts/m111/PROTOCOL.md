# Protocol of step M111: how often one search runs, in the kernel, in `Meta` and compiled

Brief: `doc/TASK-LEAN-AFTER-928.md`, M111. Base: aa683e36 (#920), Lean 4.36.0. The fourteen ways are the definitions of `Cleap/Bridge/M111Share.lean`. They give the same number, by proof.

Written before the counts, but after a small trial outside the repository: `bound`, `twoCalls`, `sameNumber` and `sameTest` in the kernel, and the compiled code of these four.

## What is counted

**The unit is one search**: the calls of the test `none7`, divided by the numbers in a search. Counts repeat exactly. Times are given beside them.

| Where | How |
| --- | --- |
| Kernel | it checks `way n = n` by `rfl`, and its own counter of unfolded definitions says how often `none7` was unfolded |
| `Meta` | `whnf (way n)`, with caches empty at the start, by its counter. With smart unfolding on and off |
| Compiled | a program calls `way n`. Each step of a search makes one record, so the small objects made are counted. The generated code is read too |

Sizes: 200 and 400 in the kernel and in `Meta`, and 10,000 and 20,000 compiled. The unit must be the same at both.

## What I expect

| Way | Kernel | `Meta` | Compiled |
| --- | ---: | ---: | ---: |
| `oneField`, `bound`, `matched`, `twoCalls`, `continued` | 1 | 1 | 1 |
| `apart`: two calls in two functions | 1 | 1 | **2** |
| `sameNumber`: `n + 0` | 1 | 1 | 1 |
| `sameTest`: another name | 2 | 2 | 2 |
| `wrapped`: the test written out | 2 | 2 | 1 |
| `provedTest`: equal by a proof only | 2 | 2 | 2 |
| `underBinder`: under a binder that runs three times | 1 | 1 | **3** |
| `unused`: a field that isn't used, from another function | 1 | 1 | **2** |
| `branchArgument`: a branch that isn't taken, as an argument | 1 | 1 | **2** |
| `branchBound`: the same in one function | 1 | 1 | 1 |

Four more, for the kernel only:

- `provedTest n = n` through the theorem `provedTest_eq`, and then `rfl`: **1**.
- `twoCalls n = n` as two theorems, one after the other: **2**, since nothing is kept from one declaration to the next.
- With `none7`, `step` and `search` marked reducible, and marked irreducible: no change in the kernel. `Meta` at its usual setting is stuck at irreducible ones, and with all definitions open it counts as before.

A row that comes out differently stays in the report as a wrong expectation.

## Changed after the first counts

**The unit was wrong.** In `provedTest` the second search does run, but the kernel and `Meta` remember each `none7 k` from the first. So the calls of the test say 1 where there are two
searches. Now the steps of the searches (`step`) are the unit, and the calls of the test stand beside them. The expectations are unchanged.

`continued` has no `step` and makes other small objects than the rest. There the calls of the test count in the kernel and in `Meta`, and the generated code when compiled.
