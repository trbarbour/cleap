# Step M132: which reasons for a refusal need a proof

Brief: `doc/TASK-LEAN-AFTER-1017.md`, M132. Base: d6dcdf9a6a772216f3024df88c2bca27dafd68fc, which has M116. No command, limit or message is changed, and no command uses what is new here.

## 1. Result

After a check that fails, a reason is read by reduction in `Meta`. Two policies were compared:

- **every**: the kernel proves every reason before it is said, as in M116;
- **recovered**: the kernel proves a reason only if the check had *stopped* at a limit. If the kernel had finished and rejected the evidence, the reason is said as it was read, and is called so.

**`recovered` makes a refusal about 30% cheaper, and costs what the command costs today.** Both accept the same evidence, install the same theorem and say the same after a stop. Accepted evidence costs the same by both, and the same as with the command, installation included.

**What is given up is one guarantee: a reason after a rejection has no proof.** The kernel did reject the evidence, but that the *named line* is the wrong one rests on the reader. A reader that gives the reason of other evidence is caught by `every` and repeated by `recovered`. That is the guarantee
the command gives today. In 46 requests no reason that was read was wrong.

**Recommendation, if a command ever takes one of them: `recovered`.** It spends the second proof where nothing else speaks against the evidence.

## 2. The guarantees

One function, `judge`, decides for both policies, over any monad. The commands' monad runs it. With `Id` the following is proved, for all answers of the kernel and of the reader (`M132Policy`):

| Theorem | Says |
| --- | --- |
| `accepted_iff` | accepted exactly if the check passed, by either policy |
| `same` | the policies differ only after a rejection |
| `proved_sound` | a reason that is called proved was read, and the kernel proved it. By M116's `refused` and `line_sound` the evidence then doesn't check, and the line is the first wrong one |
| `no_less` | whatever `every` explains, `recovered` explains with the same reason |
| `read_every` | where `recovered` gives a reason as read, `every` gives the same one with a proof, or none |
| `unasked`, `no_proof` | after a rejection `recovered` repeats the reader, whatever it says, and no proof could change that |

| | every | recovered |
| --- | --- | --- |
| the kernel rejected, the reason's proof succeeds | the reason, proved | the reason, as read |
| the kernel rejected, the proof fails or stops | no reason | **the reason, as read** |
| the kernel stopped, the proof succeeds | the reason, proved | the same |
| the kernel stopped, the proof fails or stops | undecided | the same |

So in the second row `recovered` can say more than `every`: a right reason whose proof runs out of depth. It can also say something false: a stale one.

That the kernel's rejection means `confirm … = false` isn't a theorem in either case. Only a proved reason gives that.

## 3. The 46 requests of M116

`scripts/m132/run.sh`, with the claims fixed before in `PROTOCOL.md`: each request by the command and by both policies, a whole run from the terms to the installed theorem, three runs after one that isn't counted. Without a fault: no wrong claim, no answer that changed between runs, accepted
evidence always left the declarations and entries that the command leaves, and a refusal left nothing.

| | Accepted | A reason | Rejected, no reason | Undecided | "Limit" |
| --- | --: | --: | --: | --: | --: |
| the command | 9 | 12 | | | 25 |
| both policies, usual limits | 9 | 12 | 17 | 8 | |
| both, depth 20,000 for the reading | 9 | 29 | | 8 | |
| both, depth 40,000 for the reading and the proof | 9 | 35 | | 2 | |

After the counted run the reader became an argument of `confirm` instead of a field of `Setup`, because the audit found the axiom of choice behind that field. The 12 requests at 1 and 5,001 and with chains of 100 were then run again: the same 84 answers, no fault. The times are those of the
counted run.

The first three rows are M116's numbers again. The fourth is new: **six wrong requests at 5,001 and 7,001, whose check stopped, get a reason that is proved**, by both policies. The two left are right evidence, where "undecided" is the correct word.

### Cost

Medians of three, then the median over the requests, with the range. Lean's own code runs as machine code and this package's code interpreted, as in every command.

| Usual limits | Requests | every / command | recovered / command | recovered / every |
| --- | --: | --: | --: | --: |
| accepted, with installation | 9 | 0.99 (0.92 to 1.04) | 0.97 (0.95 to 1.08) | 0.99 |
| a reason | 12 | **1.43** (1.38 to 1.58) | 1.05 (0.92 to 1.12) | **0.72** (0.64 to 0.80) |
| rejected, no reason | 17 | 1.03 | 1.00 | 0.99 |
| undecided | 8 | 1.03 | 1.02 | 1.02 |

| Deeper limits (40,000) | Requests | every / command | recovered / command | recovered / every |
| --- | --: | --: | --: | --: |
| accepted | 9 | 0.97 | 0.96 | 0.99 |
| a reason after a rejection | 29 | 2.21 (1.32 to 3.09) | 1.53 (0.94 to 2.12) | **0.70** (0.63 to 0.81) |
| a reason after a stop | 6 | 4.22 | 4.17 | 0.99 |
| undecided | 2 | 2.78 | 2.76 | 0.99 |

| ms | Command | every | recovered | every, 40,000 | recovered, 40,000 |
| --- | --: | --: | --: | --: | --: |
| number 1, wrong first line | 28 | 38 | 26 | 37 | 27 |
| number 2,001, wrong first line | 240, no reason | 247, none | 254, none | 706 | 481 |
| number 5,001, wrong first line | 477, no reason | 501, none | 535, none | 1,792 | 1,789 |
| chain of 402 lines, wrong in line 399 | 4,873, no reason | 5,009, none | 5,433, none | **10,784** | 6,875 |
| the same chain, right | 3,619 | 3,748 | 3,923 | 3,513 | 3,653 |

- **The gain** is the whole second proof, 1 ms to 3.9 s, and passes the protocol's 10%.
- **The loss** of both against the command appears only with deeper limits, where the command gives no reason at all. Most of it is the reading, which both do.
- **No loss on accepted evidence at the median.** The largest single difference was 0.3 s in 3.6 s, on the chain, and it went the other way in other settings. That is this machine's scatter.

## 4. The tests

`Cleap/Bridge/M132Tests.lean`, both policies each time:

- **A stale reason.** A reader that gives line 0 of an earlier attempt. After a rejection: `every` says "the reason that was read isn't confirmed", `recovered` repeats the wrong constant. After a stop: both undecided, for wrong and for right evidence. For accepted evidence the reader isn't asked.
- **Interruption between phases**: before the reading, before the proof, before the installation. It is thrown on each time and leaves nothing, not even the lemma of the accepted check: the environment with the lemma is put in place only after the last look at the token. `recovered` has no point "before the
  proof" after a rejection. The test says if a request never came to its point: until Codex's review of PR 1090 these four tests used a name that was taken, and tested nothing.
- **The same check again and again**: twelve whole requests under a limit that one needs most of, by each policy: always the same answer.
- **The installed theorem**: its type, its axioms (`propext`, `Quot.sound`), and the name refused the second time.

`scripts/m132/Native.lean` repeats one check with the same limit as **machine code and interpreted**. On one thread 1 of 12 passes, and each on a thread of its own 12 of 12, in both. The thread costs 0.4 to 0.9 ms a check.

## 5. Limits of this

- An interruption *during* the installation can leave the lemma, as with the command today. Step M127 (PR 1045) has a boundary for that. It isn't in the base.
- Two queries and synthetic evidence, M116's. The reader made no mistake in them, so how often a stale or wrong reason would occur can't be said. The test makes one by hand.
- The memory limit has a case and no test.
- The theorems are about `judge`. That the phases do what their answers say, for example that a stopped kernel answers `stopped`, rests on Lean's kernel interface.
- M116's test counts constants after an interruption with a list that only has the kernel's. M127 found that a theorem that only the elaborator lists isn't in it. The same holds for the counts here, but nothing is registered with the elaborator before the installation.

**First unmet obligation:** a proof that the reader is right, that is, that `readRefusal e = some why` implies `e = some why`. It is a program in `MetaM`, so there is no such theorem today. With one, `recovered` would give up nothing.

## 6. Checks

On the base, all exit 0: `lake build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the seven `scripts/check-*.sh`, `value_readers.py`, `import-bounds.py`, `mypy --strict` for `summary.py`, and `scripts/m132/run.sh`. Left to CI: `scripts/test-checks.sh`.
