# Protocol of step M131: step M103's proof, then step M115's mix, then the test

Brief: `doc/TASK-LEAN-AFTER-1017.md`, M131. Written before the first measurement. Baseline: `main` at d6dcdf9a, which has M103 (PR 960) and M115 (PR 1023). Lean 4.36.0.

**Two ways:** `#logic_neg_show` as it is (`settle?`, else the test), and `M131Route.answerText` (`settle?`, else `mix?`, else the test). Everything after that is the command's own code. Both make the message in one process, right after each other, in an order that turns with the round.

**Runs:**

- `routes`: the way that each of the 216 client requests of step M33 takes, and what its inputs are made of. **Prediction** (REPORT-M115): 208 by the proof, 6 by the mix, 2 by the test. The six are those with a pair as input, the two those whose only input is an unknown.
- `cases`: the thirty requests of step M115, among them the one that missed its limit (`lo` as 300 successors, `z` = 10^30, the value 600: 561 ms), and four **held out** ones that no earlier step has timed as a mix: the tutorial's `qa` with the inputs `(⊥, 10^30)`, `(10^30, ⊥)`, `(succ 0, 10^30)` and `(0, 10^30)`. A new process for
  each request, three rounds; the one that missed gets ten.
- `client`: the 216 client requests, two rounds.

**What counts:**

- **Messages:** the same every time. Where the command as it is gives up and the other doesn't, that is a gain.
- **Large cases:** each that isn't a number read by a guard is answered in less than half a second. The earlier miss is measured again and keeps its limit of half a second. No waiver carries over.
- **Loss, for the 216 requests:** the rule of `doc/DECISION-M103.md`. A request whose median is more than 100 ms, or more than 5%, slower is run eight more times, and all ten decide. One that remains more than 100 ms slower is reported by name, whatever its heartbeats are and whatever way it takes. Heartbeats only supplement the times.
- **The noise:** the 208 requests that the proof settles run the same steps in both ways, so their differences show what the method can't tell apart. That explains a loss at most; it doesn't remove it from the report.
- **The two requests of M115 that were slower**, `pinnedBy(1) 1` and `under(100, 200) 49`, and the two that M103 was accepted with, `priced(2, 3) 3` and `round3H() 5`, get the ten runs whatever the first two say.
- **A case that ends the process** or takes more than two minutes counts as a failure of the run, and is reported.
- Memory: the largest resident size of each process is recorded. Time for all: about 25 minutes.

## Added after the ten runs

**`null`.** After ten runs four requests are more than 100 ms slower, all of them settled by the proof, so with the same steps in both ways. One, `nested(13, 12) any`, was slower in all ten. Is that chance, or does the method favour one side? Three of the four (all but `priced(2, 3) 3`, which was slower in only three of ten) are run twelve
more times against the three ways, and in the same processes twelve times **the command against itself**. These runs explain the four; they stay in the report as slower.
