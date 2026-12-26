# Report: step M82 (the shorter search by cases, measured in the command)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-754.md`, M82 (PR 811) · base: main ebae4568 with step M67 (PR 804), Lean 4.36.0 · trace: `doc/trace/M82.md` · the protocol was fixed first, in `scripts/m82/PROTOCOL.md`

**The estimated saving doesn't survive.** Step M67 found that the search for a tree of cases needn't try numbers afterwards, and estimated 14 to 20% less kernel time for a miss. In the whole command it is 2% on the client requests and nothing on the generated ones.

**The change is safe.** All messages are the same, and each caller is proved to get the same answer.

**By the rule fixed before, it isn't worth a landing.** Tim approved it on the estimate, so this goes back to Tim (section 5). The library is unchanged here.

## 1. What was compared

Two full builds of one commit, with and without `scripts/m67/shorter.patch`. The command is `#logic_neg_show` with step M47's clock. The two builds took turns, on a machine that did nothing else.

## 2. Times

Seconds. A client request counts with the median of three runs, or of all eleven for the four that were timed again.

| | Before | After |
| --- | --- | --- |
| 216 client requests, all | 172.0 | 168.2 |
| … at the median | 0.25 | 0.25 |
| … reading, in `Meta` | 82.4 | 80.5 |
| … the kernel | 83.9 | 82.5 |
| 44 generated requests, all | 370.4 | 370.1 |
| … the kernel | 178.5 | 178.6 |

By the kind of reply, client requests:

| Reply | Requests | Before | After |
| --- | --- | --- | --- |
| certified by a rule | 96 | 50.2 | 47.5 |
| certified by a tree of cases | 8 | 5.6 | 5.6 |
| has a result | 75 | 24.0 | 23.9 |
| unanswered | 33 | 92.0 | 91.0 |

- **One request gains:** `M13Client.round3H` with the value 5 takes 5.1 s instead of 7.5 (eleven runs). It is certified by another rule, so no reason is shown, and the trials are really saved.
- **`wide:80() any`** isn't shown by today's command, before or after: it stops at the recursion depth after 19 s, in each of the five pairs.
- **Immediate successes** neither gain nor lose.

**No client request loses more than 100 ms.** Three did in the first three runs, by up to 0.28 s of 6.6. Eight more runs of each didn't repeat it. The generated requests ran once each. Five of them were over 0.1 s slower and four over 0.1 s faster, by up to 1.8 s of 34, so I read nothing into single ones.

## 3. Why the saving is lost

A reply without a certificate also displays a reason, such as "undecided: still climbing". `AnyWitness.why?` reads that reason from the same search **with** its trials (`shareOf`). So the trials are run in any case. Until now the kernel met the same term twice and reused the first result. Leaving the trials out of one of the two saves nothing.

Step M67 timed the claim "the table returns nothing" alone, without the reason. That is why its estimate was too high.

This explanation is from the definitions and fits the times. I didn't trace the kernel's cache.

The trials could go only if the displayed reason no longer said whether numbers were found. That would change messages.

## 4. Callers, and proofs that rely on the definition

`refute?` has two callers in the library, `tree?` and `valueTree?`. `M82Tests.same_tree` and `same_valueTree` say that both give the same with the shorter search, for every environment, term and value. No message differs on the 216 client and 44 generated requests, and with the patch all pinned messages of the project hold.

With the patch, these proofs that unfold `refute?` had to change or needed a check:

| Proof | With the patch |
| --- | --- |
| `M10Tests.t5_open` | relied on the old definition; three lines more |
| `M9Cases.refute?_ok`, `settled_exact` | one line shorter; one line more |
| `M67Miss.openAt_refute`, `refuteOnly_eq` | shorter; the second holds by definition |

Nothing else in the project relies on it: both full builds pass with `--wfail`, and so does `lake test`.

## 5. For Tim to decide

- **P1. Leave the change out.** I recommend this. The patch stays in `scripts/m67`.
- **P2. Land it all the same.** The definition gets a little simpler, and one client request in 216 gets faster. The work is done, on the branch `claude/m67-shorter-search`.

## 6. Checks

**Commands:** `scripts/m82/run.sh DIR AFTER`, about an hour. **Raw data:** the `.tsv` files and `summary.txt` in `scripts/m82`.

**Machine:** a cloud container with 4 processors and 15 GB, Intel Xeon at 2.60 GHz.

**Assumptions:** none beyond the theorems' own. **Axioms:** `propext` only. **Trusted:** Lean's kernel, and the clock.

**First failure:** the rule "at least 5% less on one of the two sets".

**Open:** requests of real users. The client requests are the project's own.
