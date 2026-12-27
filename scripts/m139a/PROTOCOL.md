# Protocol of step M139A: a reason after a stopped check only with a proof

Written before the counted runs. The command before is the one of 829d8241 (PR 1160), in a checkout of its own. Both checkouts run the same file, `Runs.lean`, on the public command.

**Requests**, 37. `boxes` at the public numbers 1, 2,001, 5,001, 7,001, 20,001 and 1,000,000,001 with right evidence, a wrong first line, a wrong second line and a wrong end. Chains of 100 and 400 lines at 1, and of 50 and 100 lines at 5,001, right and wrong at the last. A request about one value of 20,001. Right and wrong
evidence at a public number that is a computation, and at a limit of 100 heartbeats. The kernel's check stops in 25 of them.

**Claims**, those of `scripts/m128a/compare.py`:

1. The same requests are accepted, and each adds the same constants with the same types, proofs and axioms.
2. **Every answer keeps its words.** Tim allowed that a reason is lost where its proof stops. If one is, it counts as a failure here and is named in the report.
3. No right evidence is called refused, and none that is wrong is accepted.
4. No request takes 100 ms longer at the median. The study (REPORT-M139) leads one to expect that this fails for wrong chains of 50 and 100 lines at 5,001, which Tim was told.

**Time.** The whole command. The checkouts take turns (before, after, after, before). In each a request runs once uncounted and then three times, so there are six counted runs a side. A request that is 100 ms slower runs again with `ONLY`, twice.
