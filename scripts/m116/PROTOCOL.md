# Step M116: what is measured, fixed before the counted run

Brief: `doc/TASK-LEAN-AFTER-976.md`, M116. Tree: base d4b040b4 with `Cleap/Bridge/M116Stops.lean` and `M116Tests.lean`. While they were written, runs used the public numbers 1, 300 (computed), 401, 2,001 and 5,001 and
chains of 100 and 400 lines. The numbers 701, 1,301, 3,301 and 7,001 and the chain of 250 lines are unseen.

**The questions.** Does a limit ever lead to a wrong claim? What does a caller of the command learn, and what does a caller of the harness learn? What does the difference cost? How fast does an interruption arrive?

## The requests

`boxes` of `M98Client` with the public number k, for each of the eight numbers, with right evidence, a wrong first line, a wrong second line and a wrong end, and right evidence for the table without the entry. Then chains
of 100, 250 and 400 lines, right and wrong in the last copy. All are given by a function. 46 requests.

## The runs

1. **The command** (`#logic_neg_confirm`) under Lean's usual limits: what it says, in the groups accepted, a reason, a limit, other. Three runs after one that isn't counted.
2. **The harness** with the same limits, and with a depth of 20,000 for the reading alone. The same groups, by constructor. Three runs after one that isn't counted. Nothing is added to the environment.
3. **The stages alone**: the check, the reading and the proof of the reason, with time and small allocations, one run each.
4. **The grid**: requests with k up to 3,301, each under 32 choices of limits: check depth 100 or 512 with 1 or 200,000 thousand heartbeats, reading depth 512 or 20,000 with 100 or 200,000, reason depth 100 or 512.
5. **Interruption** of the command on the chains of 400 lines, right and wrong, after 50, 300, 900, 1,500 and 2,500 ms: whether the exception is an interruption, how many constants stay, and how much later than asked it came.

## The rules

- **A wrong claim** is `accepted` for wrong evidence, or a reason for right evidence, or a line other than the one made wrong. One is enough to fail the harness.
- The harness passes on cost if accepted evidence takes under 10% longer than with the command, at the median over the requests. Refused evidence needs one proof more, and its cost is reported without a threshold.
- An interruption passes if it is never turned into anything else, and if no constant stays.
- Times are for one machine with nothing else running: median and largest. Kernel checks, compiled reading and whole commands are named as such.

## Added after the counted run

The review found three faults in the tools, and none in an answer. A wrong claim in one of the first repetitions would have been overwritten by the last one. A constant left by an interruption was printed and didn't fail the
run. And the count of small allocations was called kB. All three are repaired, and the whole run was repeated for its answers, beside other work.
