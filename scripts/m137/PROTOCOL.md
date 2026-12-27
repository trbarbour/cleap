# Protocol of step M137: whether the finder is asked, and its rows, on large inputs

Brief: `doc/TASK-LEAN-AFTER-1033.md`, M137. Written before the first measurement; only the messages of `M137Tests` had been seen, without times. Baseline: `main` at b19ded70 (#1143). Lean 4.36.0.

**Two ways,** both read by reduction in `Meta`, as step LU2's command does:

- **As it is:** `M39When.eligible` in one piece; the rows from the environment (`plainRows`, the rows of step LU2).
- **New:** `M137Cheap.look`, one test after another (is one answer asked for, the term, the inputs), and `rowsOf`.

Taking the request apart (`Target.of`) is the same for both and is timed alone. Both ways run in one process, right after each other, in an order that turns with the round. **Each stage has 200,000 heartbeats for itself**, the limit of a command. In the real command all stages share it.

**Requests:**

- `cases`: the request `sum` of step M91 (`lo ≤ a ≤ b`, the result `a + b`, and an input `z` that no guard reads) with numbers that are read or not, also as successors; a small term beside a pair, with an unknown hidden in it; a supplied answer; a choice; and four **held out** cases. A new process for each, five rounds. The pairs, the supplied
  answer and the choice are terms written by hand, since the generated queries with such inputs aren't in the grammar.
- `client`: the 216 client requests of step M33, five rounds.

**What counts:**

- **Agreement:** the same verdict and the same rows wherever the way as it is gives any. The script stops at a difference.
- **Large:** with numbers of 10^30 that are written as numbers, read or not, the new test and the new rows take less than 100 ms each.
- **Unsupported:** a request that is refused because an answer is supplied or because of its term takes the new test less than 10 ms at the median, and no longer with 10^30 than with 3 (within 5 ms).
- **Loss:** every client request on which the new test or the new rows are more than 100 ms slower at the median is named. More than 5 ms is counted.
- **Successors:** a long number that is written as successors has to be counted. No gain is expected there beyond the second count that falls away.
- A stage that passes its limits is `stopped`, and is reported as such, never as "refused". A process that ends is a failure of the run.
- Not timed as a gain: the finder, the kernel's check, and the message. Time for all: about 10 minutes.

## Changed after a first run was begun

**That run was stopped after thirteen cases, and is thrown away.** Its stages ran with one cache, so the way that came second reused what the first had reduced: 3,000 successors were "counted" in 4 ms. Now every stage starts with empty caches. **Added:** the test and the rows together with one cache, as in a command, where the rows can use what the test
has reduced. The requests, the ways and the rules are the same.
