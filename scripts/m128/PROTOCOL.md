# Step M128: what is tested, and how

Brief: `doc/TASK-LEAN-AFTER-1017.md`, M128 (PR 1033). Base: 6e98e1c3dd945540de99df884d82dddcf21c889b. Written on 27 December 2026 after reading Lean's sources and before any code.

## The route

`#logic_neg_confirm` → `M19Confirm.checked` → `mkAuxLemma` → `addDecl` → the kernel, which answers `Except Kernel.Exception Environment` → `throwKernelException` → `try … catch` in `runConfirm` → `readRefusal`.

What I expect from the sources: `Kernel.Exception` has a constructor for each limit. `throwKernelException` keeps `interrupted` and turns every other constructor into text. The `catch` then can't tell a limit from a rejection, and if the reading of a reason stops at a limit of
its own, that exception replaces the first.

## Requirements

- **R1.** The adapter's answer has the kernel's constructor: accepted, rejected because the types differ, stopped at a limit and which one. It is made from the constructor and never from the text.
- **R2.** The same evidence is accepted as by `checked`, under the same limits and in one check. After an acceptance the environment is the same.
- **R3.** Every failure carries the exception that `checked` throws. A failure that isn't one of the above is thrown, as it is. An interruption is thrown on.
- **R4.** A failure to read a reason doesn't replace the kernel's verdict.
- **R5.** No second check to find out the reason, no use of M116, no change to the command.

## The feeds

1. A proof whose type is wrong inside, which the kernel rejects with another constructor than for a wrong statement.
2. Evidence by a rule that the table doesn't have.
3. Right evidence that is stopped by the depth limit, and by the heartbeat limit.
4. Wrong evidence that the kernel does reject and whose reason can't be read, because the reading stops.
5. The token set before the check.

## The runs

`run.sh` takes the request `boxes` of step M98 and its table without `guardsClash`, at the public numbers 1, 100, 1,000, 2,001, 4,000, 5,001 and 8,000, with right and with wrong evidence, under the usual limits, a depth of 200 and of 20,000, and a limit of 1 thousand heartbeats
for the kernel: 2 · 7 · 2 · 4 = 112 checks by each route, each in a state of its own. The claim fails if one is accepted by one route only, if the environments then differ, if the exceptions' texts differ, or if the adapter throws where it should answer. The time of both routes is compared at the median. Half a second or 5% more is a loss.

## After the first run

The first counted run broke the claim in 14 of 112 checks, all with the limit of 1 thousand heartbeats and the smaller table: `checked` rejected and the adapter stopped at the heartbeats. The cause was the adapter, not chance. The kernel counts heartbeats for each thread, and `addDeclCore`
goes on counting where the check before ended. `Lean.addDecl` starts at 0 only because registering a theorem happens to run a task on the same thread. The adapter now checks in a task of its own (`checkFresh`), and `M128Tests` pins the difference. The run was repeated whole, with the
claim and the inputs unchanged. The requirement this belongs to is R2.
