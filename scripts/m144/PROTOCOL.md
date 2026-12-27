# Step M144: both reasons after two stops, fixed before the run

Brief: `doc/TASK-LEAN-AFTER-1147.md`, M144, the second proposal of step M135B. Tree: main 087b1f36. Before this was written nothing had been measured. The six requests of step M135B are known from its records.

**The question.** When the fast way of `#logic_neg_find` ends without an answer and the table then stops at one of Lean's limits, only Lean's message about the table is left. `#m144_find` is a private version of the command that keeps both. Does it say what is true, does it leave every other
reply as it is, and what does it cost?

## The requests

1. **The 77 of step M135B**, as `scripts/m135b/queries.py` writes them, with the limits 200,000 (three times for each command), 20,000 and 10,000 (once). At 200,000 six of them stop twice: `thick:1`, `2`, `7`, `8`, `10` and `digits:22`.
2. **The 26 weeks of step LU1 with four times the hours**, with a search that may do no round, so the table is always asked. 12 of them stopped in step M135B's run.
3. **Held out**: 12 `thick` and 12 `digits` of seed 1441, not run before by anyone, at 200,000, once.

One after another on an idle machine. The two commands take turns, and which is first changes from request to request.

## The rules

- **A.** Where `#logic_neg_find` completes a reply, `#m144_find` gives the same bytes. An exception is a limit of 20,000 or 10,000 where the budget ends within 1% of what the request needs, and each is named.
- **B.** Where `#logic_neg_find` ends at a limit of Lean's after the fast way ended, `#m144_find` gives the first reason, the limit, the stage and what can be done. No request ends in a bare message of Lean's, except where the limit was reached before the fast way began.
- **C.** No reply says "refused" or "no result" that `#logic_neg_find` doesn't.
- **D.** The median of the paired differences is at most 100 ms for each kind, and each request with a median of more than 100 ms is named, slower or faster.

Interruptions, a rejection by the kernel, errors that aren't limits, and a message made when nothing of the limit is left are tests in `Cleap/Tests/M144Tests.lean`, not measurements.

**Expected:** A, B and C hold. D holds: the private version reads the same parts in the same order. The cuts of the table's round are known in some of the double stops only.
