# Protocol of step M103: `#logic_neg_show` with a proof in place of its test for total inputs

Brief: `doc/TASK-LEAN-AFTER-867.md`, M103 (P1 of `REPORT-M91.md`).

Tim agreed on 26 December 2026 that a proof takes the test's place where all inputs are written as numbers, if the 216 client requests of step M33 keep their messages and don't get slower.

**A first run was thrown away.** It compared two builds in processes that took turns, three rounds. All messages were the same, but the machine's speed changed by up to a quarter between rounds: one side took 151, 153 and 190 s, the other 167, 156 and 189 s.
The protocol for the second run was written before it:

- `command.py`, about 40 minutes: the command makes each message twice in one process, with the test and with the proof, right after each other, and in turned order each round. Four rounds. The median of a request counts.
- **Messages:** every one must be the same.
- **Time:** a request whose median is more than 100 ms, or more than 5%, slower is run eight more times, and all twelve decide. If one remains more than 100 ms slower, or if all together get slower, Tim gets the numbers before anything lands.
- `large.sh`: the request `sum` of step M91 (`scripts/m91`), small and with large inputs, both ways, each in a new process, three times.

## Added after the second run

Two requests of 25 and 10 s were still 0.3 to 1.0 s slower at the median of twelve runs, while single pairs differed by up to 6.6 s in both directions. So `command.py DIR work` counts something that doesn't depend on the machine's speed: Lean's heartbeats, the small allocations of the
elaborator and the kernel. One round of all 216 requests.
