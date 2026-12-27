# Protocol of step M115: a proof for the inputs that are written as numbers, a test for the rest

Brief: `doc/TASK-LEAN-AFTER-928.md`, M115. Written before the first measurement. Baseline: `main` at e65d299e, which has M103 (PR 960). Lean 4.36.0.

**Two ways:** `#logic_neg_show` as it is (step M103: the proof if every input is written as a number, else the test for all), and the same with `M115Parts.mix?` in the place of `Asked.settle?` (each input that is written as a number is proved, the
rest is tested). Everything after that is the command's own code. Both make the message in one process, right after each other, in an order that turns with the round.

**Requests:**

- `ways`: how the inputs of the 216 client requests of step M33 are written. No time counts.
- `cases`: the request `sum` of step M91 (`lo ≤ a ≤ b`, the result `a + b`, and an input `z` that no guard reads) with fifteen pairs of inputs, for any result and for the value `2 lo`, a new process for each, three rounds. They were chosen before anything was timed: mixed forms with a small and with a huge `z`;
  forms from which nothing can be gained, because the number is written as successors; an unknown beside a huge number; and two in which both are numbers. The tests have shown some of them to work, without times.
- `client`: the 216 client requests, two rounds.

**What counts:**

- **Messages:** the same every time. Where the command as it is gives up and the other doesn't, that is counted as a gain and shown.
- **Gain:** a request that mixes a huge number that no guard reads with another form is answered in less than half a second.
- **Loss, for the 216 requests:** the rule of `doc/DECISION-M103.md`. A request whose median is more than 100 ms, or more than 5%, slower is run eight more times, and all ten decide. One that remains more than 100 ms slower is reported by name, whatever its heartbeats are. Heartbeats only supplement the times.
- **Loss, for the fifteen cases:** more than 100 ms or 5% at the median of three is reported.
- **A case that ends the process** or takes more than two minutes counts as a failure of the run, and is reported.
- Time for all: about 25 minutes.

## Added after the first run of `cases`

**That run is thrown away.** An environment has the last input first, and the script put `lo` there. So the huge numbers stood in the input that a guard reads, and the least result was wrong. Only the script's order is changed: the fifteen pairs, the ways and the rules are the same.
What the run showed by accident: a huge number that a guard reads still makes the command give up, in 0.6 s instead of 2; and `z` unknown beside a huge `lo` was answered in 0.05 s where the command as it is gives up.
