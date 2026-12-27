# Step M128: where the kernel's reason gets lost

Brief: `doc/TASK-LEAN-AFTER-1017.md`, M128 (PR 1033). Base: 6e98e1c3dd945540de99df884d82dddcf21c889b. No command, limit or message is changed, and no command uses what is new here.

## 1. Result

**The kernel says exactly why it fails, and Lean's `addDecl` turns that into text.** `#logic_neg_confirm` then can't tell "this evidence is wrong" from "the check stopped at a limit". It looks for a reason in both cases, and when that search itself stops, the user sees only
the search's own error.

**An adapter that keeps the kernel's answer is about 20 lines** (`Cleap/Bridge/M128Typed.lean`). It checks once, under the same limits, and says accepted, rejected, or stopped and at which limit. It never reads a text. In 112 checks by both routes it accepted the same evidence, left
the same environment and carried the same exception.

**The kernel's heartbeat limit isn't per declaration.** The kernel counts for each thread and doesn't start again by itself. Step M116 had met this (PR 1025), and the first version of the adapter still fell into it. New here is why `Lean.addDecl` mostly doesn't, and that it does for a block of definitions (section 4).

## 2. The route, and what each step loses

| Step | What it has | What it passes on |
| --- | --- | --- |
| the kernel | `Except Kernel.Exception Environment`, with a constructor each for a wrong statement, the depth, the heartbeats, the memory and an interruption | all of it |
| `throwKernelException`, in `addDecl` | the constructor | **only an interruption keeps its identity.** Every other constructor becomes an ordinary error with a text |
| `try … catch` in `runConfirm` | an ordinary error | the same branch for a rejection and for a limit |
| `readRefusal`, the search for a reason | nothing of the kernel's error | if it finds nothing, the first error is shown. **If it stops, its own error replaces the first** |

So the command gives one and the same message for right evidence at 5,001 (the kernel stopped) and for wrong evidence at 2,001 (the kernel rejected it, and the search stopped): "maximum recursion depth has been reached".

**Since then step M107A (PR 1050) has landed.** The command now names the wrong line at 2,001, and for right evidence at 5,001 it shows the kernel's "deep recursion detected". `M128Tests` pins that. The route is the same, and so is the cause: where a number is itself a long computation, right and wrong evidence can still end alike, and no
message says that nothing was decided. Everything else in this report is about the base.

**A second place, in `#logic_neg_show`:** `NegShow.confirms` asks the kernel itself, has the constructor, and turns all of them into text, the interruption too. An interruption there counts as "not confirmed" (`shown` in the tests). It is left as it is.

## 3. The adapter

`checked` returns a `Verdict`:

- `accepted`, with the auxiliary theorem, cached as `mkAuxLemma` does it;
- `rejected`, for the constructor `declTypeMismatch` only;
- `stopped`, with the limit: depth, heartbeats or memory;
- anything else is thrown exactly as `addDecl` throws it. An interruption goes on as one.

`outcome` looks for a reason only after a rejection. If the search fails, the verdict stays "rejected" and the failure is told beside it.

| Fed | What the command's `catch` gets | The adapter |
| --- | --- | --- |
| right evidence | accepted | accepted |
| a rule that the table doesn't have | declaration type mismatch | rejected: the table doesn't have the rule guardsClash |
| wrong evidence | declaration type mismatch | rejected: line 0 is the first that doesn't follow |
| right evidence at 5,001 | deep recursion detected | undecided: stopped at the recursion depth limit |
| right evidence, 1 thousand heartbeats | deterministic timeout | undecided: stopped at the heartbeat limit |
| wrong evidence at 2,001 | declaration type mismatch | rejected, and the reading of a reason stopped: maximum recursion depth |
| a proof that is ill-typed inside | application type mismatch | thrown, the same exception |
| an unknown constant, or a statement that is no proposition | an ordinary error | thrown, the same exception |
| the token set | the interruption | the interruption |

**What "rejected" means.** The kernel compared the statement with what the proof shows, within its limits, and they differ. It isn't a proof that the evidence is invalid. That would be a theorem about `confirmAny`, which is M123's and M132's subject.

**Not fed:** the memory limit. The constructor is mapped, and no test makes the kernel run out of memory.

## 4. The kernel's heartbeats

M116's report has the trap itself: the count goes on between checks on one thread, `IO.setNumHeartbeats` doesn't reset it, a new thread does. The rest is new.

The first counted run broke the claim in 14 of 112 checks: with a limit of 1 thousand heartbeats and the smaller table, the old route rejected and the adapter stopped. `scripts/m128/Beats.lean` isolates the cause: the same
right proof eight times on one thread, with a limit that suffices for one check.

| Way | Accepted, of eight |
| --- | --: |
| `addDeclCore`, one after the other | **1** |
| the same, with `IO.setNumHeartbeats 0` or `withCurrHeartbeats` between them | **1** |
| the same, with a promise between them whose continuation runs on this thread | 8 |
| the same, with `addConstAsync` between them, thrown away | 8 |
| each in a task of its own (`checkFresh`) | 8 |
| `Lean.addDecl`, a theorem | 8 |
| `Lean.addDecl`, a block of two definitions | **2** |

- The kernel's count is one per thread, and it isn't the count that `IO.getNumHeartbeats` shows. Only a task that begins sets it to 0. In the library's machine code, `reset_heartbeat` is called at two places, neither in the kernel's `check_heartbeat`. I read the disassembly, not Lean's C++ source.
- `Lean.addDecl` gives a theorem the whole limit only as a side effect: registering it early runs a continuation on the same thread. A block of definitions isn't registered early and gets what is left.
- **After one stop every further check on that thread stops at once**, right or wrong.

The adapter therefore checks in a task, `checkFresh`. `M128Tests` pins the difference. This isn't a danger for what is proved: a check that stops accepts nothing.

**Who calls the kernel directly in the tree?** `NegShow.confirms` and `I31Emit.askKernel` do, under the user's limit. A command that makes a single check isn't affected. `scripts/body-needs.lean` (steps I20 and I22, run by hand) does it for many constants in a loop, with a limit of 20 million. By its text it could
report a constant as refused only because the ones before it used up the limit. I didn't run it.

## 5. The counted runs

`scripts/m128/run.sh`, on an idle machine, with the claim fixed beforehand (`PROTOCOL.md`): seven public numbers from 1 to 8,000, right and wrong evidence, two tables, four settings of the limits, every check by both routes in a state of its own.

| | First version | With `checkFresh` | Again |
| --- | --: | --: | --: |
| The claim failed | **14 of 112** | 0 of 112 | 0 of 112 |

The run also fails if the adapter throws where it should answer. Until Codex's review of PR 1080 it counted a thrown error as a rejection. The run after that gave the same numbers.

The adapter's answers in the later runs: 15 accepted, 71 rejected, 12 stopped at the depth, 14 at the heartbeats. **For 26 of 97 failed checks the command's `catch` couldn't know that nothing was decided.**

Time of the check, the adapter against `checked`. The machine was started again between the two groups of runs, and the same script gives other numbers since:

| Checks that take | Number | Before (3 runs): ratio, difference at the median | After (6 runs): ratio, difference at the median |
| --- | --: | --: | --: |
| all | 112 | 1.02 to 1.04, +0.04 to +0.12 ms | **1.19 to 1.34, +0.36 to +0.49 ms** |
| less than 2 ms | 68 to 70 | 1.08 to 1.17, +0.06 to +0.14 ms | **1.32 to 1.51, +0.34 to +0.47 ms** |
| 2 to 50 ms | 12 to 14 | 0.97 to 1.00 | 0.97 to 1.08 |
| 50 ms or more | 30 | 0.99 to 1.00 | 0.99 to 1.03 |

**By the protocol's measure, 5% at the median, this is a loss**: a fixed 0.1 to 0.5 ms for each check, probably for the change of thread. The sum of all checks is between 2% smaller and 4% larger. The first version, without the task, was at 0.87 at the median, and wrong. The time of the whole command isn't
measured here, because no command uses the adapter. The largest single difference was 190 ms, in a check of several hundred.

## 6. What this suggests

1. **For the "check stopped" message in `#logic_neg_confirm`** (approved by Tim on 27 December): this adapter supplies what it needs, the limit's name from the kernel's constructor, without a second check. Installed evidence would then come from the adapter instead of `mkAuxLemma`, so that change has to compare the
   installed theorem again, on the command itself.
2. **A rule for later steps:** whoever calls `addDeclCore` more than once in a command under a limit uses `checkFresh`.
3. Lean's count per thread may be worth a note to its maintainers. That is Tim's decision.

**First unmet obligation:** that both routes accept the same evidence is tested, not proved. The kernel's function is opaque in Lean, so there is no equation to prove it with.

## 7. Checks

On 6e98e1c3, and again with main 30d74324 merged, all exit 0: `lake build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the seven `scripts/check-*.sh`, `value_readers.py`, `import-bounds.py` and `scripts/m128/run.sh`. There is no Python here. Left to CI: `scripts/test-checks.sh`.
