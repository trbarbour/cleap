# Report on step M139A: a stopped check names a wrong line only with the kernel's proof

Base: main f9256e40 with step M139 (PR 1160). Tim decided this on 27 December 2026, on the result of [step M139](REPORT-M139.md). It completes what [the review of M116](../REVIEW-LEAN-AFTER-1017.md) asks for: after a stop, "undecided" unless a refusal is established independently.

**What changes for a user.** `#logic_neg_confirm` asks Lean's kernel to check evidence. If that check stops at a limit, the command can still find a wrong line, by reduction in `Meta`. Until now it said "this evidence is refused" on that alone. Now it says so only if the kernel proves that this is the refusal. Otherwise it says

> The check stopped at the recursion depth limit. Whether this evidence is valid remains undecided.

**In 37 requests no answer changed.** Every wrong line that was named before is named now, up to a public number of 1,000,000,001. So the change is in what stands behind the words.

**What doesn't change:** which evidence is accepted, the limits, the installed theorem, and what is said after a check that the kernel finished.

## 1. The five cases

| The kernel | A reason is read | The command says | Before |
| --- | --- | --- | --- |
| accepts | (not tried) | the theorem | the same |
| rejects | yes | refused, with the reason | the same |
| rejects | the reading stops | refused, the reason can't be read | the same |
| **stops** | **yes, and the kernel proves it** | **refused, with the reason** | the same words, without a proof |
| **stops** | **yes, and the kernel doesn't** | **undecided** | refused, with the reason |
| stops | no, or the reading stops | undecided | the same |

## 2. How

`M19Confirm.proves` asks the kernel for `refusal? … = some why`, the command's own refusal at this request. For a derivation the proof goes through `M139Link`: the refusal is computed from the numbers, and a theorem says that it is the command's. So the public number isn't counted, and the proof fits where the check didn't. For other evidence the kernel computes the whole refusal.

The proof is checked under the command's own limits, with the whole heartbeat count, and thrown away. A proof that is wrong or stops, or that can't be written down because a number can't be read, gives "undecided". An interruption is thrown on.

`M139Link` was part of step M139's study. It is a module of its own now, which the study and the command both use, so nothing is defined twice.

**Another design:** say the reason and add that it isn't proved. That keeps every reason, and leaves the user with a refusal that may be false. Tim's decision excludes it.

## 3. What the command does and costs, before and after

`scripts/m139a/run.sh`, with the claims fixed before in `PROTOCOL.md`: 37 requests to the public command, six counted runs a side, in turns.

| Evidence | Before | After | Requests |
| --- | --- | --- | ---: |
| right | accepted | accepted | 4 |
| right | undecided | undecided | 8 |
| wrong | refused with a reason | refused, the same words | 22 |
| wrong | refused, the reason can't be read | the same | 1 |
| wrong | undecided | undecided | 2 |

Of the 22 reasons 15 are read after a stop, and have a proof now. The accepted requests add the same constants, with the same types, proofs and axioms.

**Time**, after to before at the median:

| Answer | Requests | Ratio, with the range |
| --- | ---: | --- |
| accepted | 4 | 1.03 (0.89 to 1.09) |
| refused with a reason | 22 | 1.00 (0.77 to 1.32) |
| undecided | 10 | 0.98 (0.81 to 1.03) |

**The loss is a long wrong derivation whose check stops.** The kernel works it out again, up to the wrong line. Tim was told of it before he decided. In ms:

| The last copy wrong, 5,001 | Counted run | Again | Again |
| --- | ---: | ---: | ---: |
| **100 lines** | 837 to 1,108 (**+270**) | 842 to 1,084 (+242) | 819 to 1,127 (+308) |
| 50 lines | 642 to 736 (+94) | 643 to 721 (+78) | 620 to 731 (+111) |

Two more requests were over 100 ms slower in the counted run, and in neither repeat. Nothing changed on their path, since their check doesn't stop:

| At 1 | Counted run | Again | Again |
| --- | ---: | ---: | ---: |
| 400 lines, right | 3,762 to 4,096 (+335) | 4,398 to 4,186 (-211) | 3,999 to 3,941 (-58) |
| 400 lines, wrong | 5,277 to 5,417 (+140) | 5,582 to 5,333 (-249) | 5,449 to 5,404 (-45) |

So a request of 4 to 5 seconds scatters by about 0.3 seconds here. Every single time is in `scripts/m139a/times.tsv`.

## 4. The tests

`Cleap/Bridge/M139ATests.lean`:

- the command at 1,000,000,001: a wrong first line is named, and right evidence is undecided. The same kind of wrong line for a request about one value of 20,001;
- **a stale reason isn't proved**, against wrong evidence and against right evidence, nor is a reason of another kind. In the study today's way called right evidence refused there;
- the proof stops by itself, at the kernel's heartbeats and at `Meta`'s depth, and a computed number can't be read: no proof, and no error;
- evidence that isn't a derivation, and of the wrong scope;
- an interruption stays one. Nothing is left in the environment.

`M128ATests` still has the message for each limit.

## 5. Limits of this

- A reason after a check that the kernel *finished* rests on the reader, as before. The kernel has refused that evidence, so only the named line is open.
- I found no request whose reason is lost. One exists in principle: a derivation so long that the proof stops and the reading doesn't.
- The memory limit has no test, as in step M128A.

**First unmet obligation:** a theorem that the reader is right. It is a program in `MetaM`, so there is no such theorem now.

## 6. Checks

All exit 0: `lake build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the seven `scripts/check-*.sh`, `value_readers.py`, `import-bounds.py`. The theorems use at most `propext` and `Quot.sound`. Left to CI: `scripts/test-checks.sh`.
