# Report on step M128A: `#logic_neg_confirm` says when its check stopped

Brief: [the review of M116](../REVIEW-LEAN-AFTER-1017.md#m116--what-a-failed-check-tells-the-user) and `doc/HANDOVER-LEAN.md`. Base: main 30d74324. Tim approved the message on 27 December 2026. It rests on steps M116, M107A, M128 and M132.

**What changes for a user.** The command asks Lean's kernel to check evidence. When that check stops at a limit and no reason against the evidence is found, the command now says so:

> The check stopped at the recursion depth limit. Whether this evidence is valid remains undecided.

The limit is named as it is: recursion depth, heartbeats or memory. Lean's own line follows, with the option that raises the limit. Before, right and wrong evidence could end in the same "maximum recursion depth has been reached".

**What doesn't change:** which evidence is accepted, the limits, the theorem that is installed, and every reason that was named before.

## 1. The five cases

| The kernel | A reason is read | The command says | Before |
| --- | --- | --- | --- |
| accepts | (not tried) | the theorem | the same |
| rejects | yes | refused, with the reason | the same |
| rejects | the reading stops | "this evidence is refused, but the reason can't be read:" and the error of the reading | that error alone |
| stops | yes | refused, with the reason | the same |
| stops | no, or the reading stops | **the check stopped, undecided** | a bare limit error |

**The third row isn't in the approved text.** It comes from the review's rule that a failed reading doesn't show that the check stopped. The kernel has decided there, and only the explanation is lost. Tim is asked about these words. Without them the bare error stays.

**The fourth row rests on what it rested on since step M107A.** The reason is read by reduction from a term that is proved equal to the check, and only wrong evidence has a reason (`M19Cert.refusalAny?_none`). The reduction itself is Lean's `Meta`, not the kernel. The review also allows an independent kernel proof of the
reason to settle a stopped check. That is stronger, and it isn't done here: it would bring the harness of M116 into the command. Step M132 measured it at about 5% more for the refusals concerned.

## 2. How

`Lean.addDecl` turns the kernel's answer into text, so the command couldn't tell a rejection from a stop (REPORT-M128). `M128Verdict.auxLemma` asks the kernel once, as `mkAuxLemma` did, and keeps the answer: accepted, rejected or stopped at a limit. Only a type mismatch counts as a rejection. In this construction, a proof by `rfl`
of `check = true`, it means that the check gives `false`. Any other answer of the kernel is thrown on as it was. An interruption is thrown on too, from the check and from the reading.

**Designs considered**

| | For | Against |
| --- | --- | --- |
| Read the text of the error | the smallest change | the text is Lean's to change, and nothing would notice |
| Check again after a failure, for the answer | the accepted path is untouched | two checks, and the second can end differently |
| **Keep the answer of the one check** | no second check, and the compiler asks for every case | `mkAuxLemma` is written out again, in 10 lines |

**The heartbeat count.** The kernel compares its limit with the count of the thread and never starts it again. `addDecl` starts it for a theorem by accident. `countAnew` does that on purpose. The test makes eight checks in a row under a limit that suffices for one: without it one passes, with it all eight.

**M128's experiment** uses the command's types and check now, so nothing is defined twice. Its comparison with the old route has that route as `M128Typed.byLean`. With the check as it is now, `scripts/m128/run.sh` still finds no difference in 112 checks, and the check takes 0.96 of the old route's time at the median. The slower figures in REPORT-M128 are those of the version with a task for each check.

## 3. What the command does and costs, before and after

`scripts/m128a/run.sh`: 53 requests to the public command, the theorem's installation included. They are the 46 of step M116, four with a computed public number, two with a small heartbeat limit, and a retry at a larger depth. "Before" is the command of the base.

| Evidence | Before | After | Requests |
| --- | --- | --- | ---: |
| right | accepted | accepted | 11 |
| right | bare error | undecided | 4 |
| wrong | refused with a reason | refused, the same words | 33 |
| wrong | bare error | refused, the reason can't be read | 3 |
| wrong | bare error | undecided | 2 |

The accepted requests add the same constants, with the same types, proofs and axioms. No right evidence is called refused.

**Time.** Each side has ten counted runs of each request, in turns. The ratio is after to before, at the median.

| Answer after | Requests | Ratio at the median | From | To |
| --- | ---: | ---: | ---: | ---: |
| accepted | 11 | 1.010 | 0.952 | 1.325 |
| refused with a reason | 33 | 1.002 | 0.959 | 1.308 |
| refused, reason not read | 3 | 0.980 | 0.970 | 1.033 |
| undecided | 6 | 0.985 | 0.900 | 0.998 |

- By the protocol's 5% there are 11 losses and one gain. The runs of one and the same command spread by 4 to 65%, and the losses moved from run to run.
- **One request was more than 100 ms slower:** right evidence of 400 lines, 4.08 seconds against 3.85. Three repeats gave the ratios 0.866, 0.999 and 0.994, so I take it for chance.
- **An earlier version was really slower.** It gave the check a thread of its own, as step M132 did. Refusals of 100 and 250 lines then took 3 to 8% longer in every run, up to 214 ms. The likely cause is that terms shared between two threads are slower to use; I tested only that the loss goes away with the thread. The check now stays on the caller's thread.

**Memory.** A public number, or a number in the evidence, that is a computation of 200,001 steps (the control of step M107A), each request in a process of its own: 2,345 MB and 2,268 MB, against 2,345 MB and 2,267 MB before. The time is the same too, 16.6 and 4.4 seconds. No reading without a limit is added.

## 4. Limits of this step

- The memory limit is named from the kernel's constructor. No run reached it.
- A limit that stops Lean before the check, while the request or the evidence is still being read, gives Lean's own error as before.
- `#logic_neg_show` has the same confusion in `NegShow.confirms` (REPORT-M128). It is left as it is.

## 5. Checks

With main bb8bc9c9 merged, all exit 0: `lake build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the seven `scripts/check-*.sh`, `value_readers.py`, `import-bounds.py` and `mypy --strict scripts/m128a/compare.py`. The runs of section 3 were made on the base. `scripts/m128a/run.sh` exits with 1 in the counted run because of the request above, and with 0 in its three repeats. Left to CI: `scripts/test-checks.sh`.
