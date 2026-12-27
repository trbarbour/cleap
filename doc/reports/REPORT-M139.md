# Report on step M139: a stopped check and a readable refusal

Brief: `doc/TASK-LEAN-AFTER-1033.md`, M139. Base: a285efb5781693d7e34ccd12d0dda2b65eb11412, which has the message for a stopped check (step M128A). Theory: `Cleap/Bridge/M139Stop.lean`. Tests: `M139Tests.lean`. **No command, limit or message changes, and no command uses this.**

## 1. Result

When Lean's kernel stops at a limit, `#logic_neg_confirm` still names a wrong line if one is read by reduction in `Meta`. It then says "this evidence is refused", although no kernel has decided that. Two things were found.

- **What is said there rests on the reader alone.** With a reader that gives a stale reason, today's way calls *right* evidence refused. No such mistake of the real reader is known: in 15 stopped requests it read the right line each time.
- **The kernel can prove these reasons within Lean's usual limits, at any size of a public number that was tried.** It proves an equal refusal, computed from the numbers, and a theorem links the two. All 15 reasons were proved, up to the public number 1,000,000,001. With the proof that step M132 has, none of the 15 was.

| After a stopped check, usual limits | Reasons said | Proved by the kernel | Time against the command |
| --- | ---: | ---: | ---: |
| `raw`: today's way | 15 | 0 | 1.02 |
| `whole`: step M132's proof | 0 | 0 | 2.03 |
| **`linked`: the new one** | **15** | **15** | **1.04** |

**The loss: a long wrong derivation.** With 100 lines at the public number 5,001, `linked` took 0.49, 0.10 and 0.30 seconds longer than the command in three runs, on 0.9 to 1.3 seconds (section 4).

**Recommendation: let the command use the `linked` proof after a stopped check.** Every refusal would then rest on a decision of the kernel. Where the proof fails, the command would say "the check stopped, undecided" as it does without a reason. That changes what a stopped check may say, so it is Tim's decision.

## 2. The three routes

They differ in one place only: the check stopped, and a reason was read.

| | What the kernel is asked | Why it stops or not |
| --- | --- | --- |
| `raw` | nothing | |
| `whole` | that the command's own refusal computes to this reason | it counts the public number in unary, as the check did |
| `linked` | that the *equal* refusal from the numbers (`M107Read.refusalAt`) computes to it, and the theorem that links the two | a public number is read as a numeral, and nothing is counted |

The command already reads its reason from `refusalAt`. Step M107 proved the equality. New are the theorem in the shape that the kernel can check (`linkAny`, `linkGuards`, `linkValue`) and the program that writes the proof (`linkedProof`).

What is proved of the decision, for all answers of the kernel and the reader:

| Theorem | Says |
| --- | --- |
| `same` | `raw` and the others agree unless the check stopped and a reason was read |
| `raw_repeats` | there `raw` repeats the reader, whatever it says |
| `stopped_sound` | the others say a reason exactly if it was read and the kernel proved it |
| `stopped_never_read` | they never say one that was only read |
| `stopped_unproved` | without the proof they say what is said without a reason: undecided |

After a *rejection* nothing changes: the kernel has decided, and the reason is said as it was read. That is step M132's advice.

## 3. The five cases of step M128A

| The kernel | A reason is read | `raw`, as today | `whole` | `linked` |
| --- | --- | --- | --- | --- |
| accepts | (not tried) | the theorem | the same | the same |
| rejects | yes | refused, as read | the same | the same |
| rejects | the reading stops | refused, no reason | the same | the same |
| **stops** | **yes** | **refused, as read** | undecided | **refused, proved** |
| stops | no, or the reading stops | undecided | the same | the same |

`M139Tests` has each case under the usual limits, and these:

- **A stale reason.** The reader gives line 0 of an earlier attempt. For right evidence at 5,001 `raw` says "refused, line 0", which is false. `whole` and `linked` say undecided. The same for wrong evidence with a wrong reason, and at the heartbeat limit.
- **The proof of the reason runs out** by itself, of depth and of heartbeats: undecided, never refused.
- **Interruption** before the reading, before the proof, before the installation, and inside the reading and the proof. It is thrown on each time, and nothing is left, not even the lemma of an accepted check. The test says so if a request never came to its point.
- **A retry.** In one environment: right evidence stops, wrong evidence is refused, right evidence is accepted at a larger depth. The installed theorem has the same type and the same proof as the one that `#logic_neg_confirm` installs.
- **Requests about one value**, and evidence that isn't a derivation. For the latter there is no link, and `linked` asks as `whole` does. Codex's review of PR 1160 found that it read the public numbers first all the same, and stopped where one can't be read. Now it looks for the link first, and a test has that case. The measured requests all have a link, and their proofs are the same.

An answer in the tests also counts the declarations and environment entries that are left. Only accepted evidence leaves any.

## 4. What it costs

`scripts/m139/run.sh`, with the claims fixed before in `PROTOCOL.md`: 58 requests, the 46 of step M116 and 12 more whose check stops. Each by the command and by every route, from the terms to the installed theorem, three counted runs after one that isn't. Every claim holds: no wrong claim, the same answers as
the command by `raw`, nothing left by a refusal, no answer that changed between runs.

| Ratio to the command, median and range | Requests | `raw` | `whole` | `linked` |
| --- | ---: | --- | --- | --- |
| the check stopped, a reason is read | 15 | 1.02 (0.95 to 1.23) | 2.03 (1.54 to 2.42) | **1.04** (0.95 to 1.37) |
| the check stopped, no reason | 5 | 1.00 (0.81 to 1.12) | 1.01 (0.78 to 1.07) | 0.98 (0.85 to 1.07) |
| the check didn't stop | 38 | 1.00 (0.82 to 1.17) | 0.99 (0.73 to 1.49) | 0.99 (0.91 to 1.22) |

`raw` does what the command does, so its range is this machine's scatter.

| ms, medians of three | Command | `raw` | `whole` | `linked` |
| --- | ---: | ---: | ---: | ---: |
| wrong first line, 5,001 | 579 | 573 | 1,220 | 613 |
| wrong first line, 1,000,000,001 | 718 | 719 | 1,451 | 789 |
| one value of 20,001 | 537 | 557 | 1,089 | 555 |
| 50 lines, the last wrong, 5,001 | 789 | 823 | 1,422 | 892 |
| **100 lines, the last wrong, 5,001** | 1,298 | 1,236 | 2,035 | **1,784** |
| 100 lines, right, 5,001 (undecided) | 955 | 1,068 | 986 | 921 |
| 400 lines, right, 1 (accepted) | 5,378 | 5,650 | 5,650 | 5,710 |
| 400 lines, wrong, 1 (rejected, no reason) | 7,296 | 6,345 | 7,022 | 6,707 |

**Requests that were 100 ms slower.** `whole` is, on every one of the 15. The others ran again, twice, as the protocol says. What the route took beyond the command, in ms:

| | Counted run | Again | Again | |
| --- | ---: | ---: | ---: | --- |
| `linked`, 100 lines, the last wrong, 5,001 | +486 | +97 | +301 | **a loss** |
| `linked`, 50 lines, the last wrong, 5,001 | +103 | +130 | +25 | **a loss, smaller** |
| `linked`, 400 lines, right, 1 | +332 | +317 | +337 | accepted, see below |
| `raw`, the same | +272 | -4 | +332 | |
| `whole`, the same | +272 | +639 | +841 | |
| `raw`, wrong second line, 7,001 | +132 | -4 | -129 | scatter |
| `raw`, 100 lines, right, 5,001 | +113 | -6 | -213 | scatter |
| `raw`, 250 lines, wrong, 1 | +223 | -39 | -187 | scatter |

The first two are the cost of the proof: the kernel works the derivation out again, up to the wrong line.

On accepted evidence of 400 lines (4 to 5.4 seconds) all three routes tend to be 0.3 seconds slower than the command. No reason is read or proved there, and the three run the same code, so it isn't the price of the proof. `whole` was up to 0.8 seconds slower with the same code, so most of it is scatter. I can't rule out a small cost of the
experiment's own `confirm`. A change of the command itself wouldn't touch that path, and would have to be measured again.

The 400-line case checks nothing more by any route. Its check doesn't stop: the kernel accepts the right one and rejects the wrong one, and the reading of the reason stops.

`scripts/m139/runs.txt` has every single time of the counted run, `again.txt` those of the repeats. `summary.py runs.txt` prints all 58 requests.

## 5. Limits of this

- The 15 stopped requests come from two queries and made evidence, with at most 100 lines. A derivation so long that the proof itself stops ends as "undecided", where today the reason is given. None of the 58 did.
- That the kernel's answer "stopped" means what it says rests on Lean's interface, as in step M128A.
- The proof is checked and thrown away. The message could offer it as a theorem, "this evidence doesn't check". I haven't built that.
- The memory limit has a case and no test, as in steps M116 and M132.

**First unmet obligation:** the reasons after a *rejection* still rest on the reader, as today. A theorem that the reader is right would close that. It is a program in `MetaM`, so there is no such theorem now.

## 6. Checks

On the base, all exit 0: `lake build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the seven `scripts/check-*.sh`, `value_readers.py`, `import-bounds.py`, `mypy --strict scripts/m139/summary.py` and `scripts/m139/run.sh`. The theorems use at most `propext` and `Quot.sound`. Left to CI:
`scripts/test-checks.sh`.
