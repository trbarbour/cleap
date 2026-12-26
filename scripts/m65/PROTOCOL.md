# Protocol of step M65: a whole reply confirmed by one equation

Brief: `doc/TASK-LEAN-AFTER-726.md`, M65. Tree: `cf83846a`. Written before the comparison was run, and committed with the program. Before that I had tried the reader, to get it working and to choose its options, on `gap any`, on the requests of `M5Client`, and on those of `M9Client`. `nested(13, 12) any` there led to the arm `core`.

## The question

`#logic_neg_show` reads a reply part by part, and the kernel confirms the status, the cuts and each explanation apart. Can it read one complete record, and let the kernel confirm that record by one equation? No part of the search runs as a program. What does the whole command cost, and what does it refuse?

## Arms

| Arm | Reading | Confirmation |
| --- | --- | --- |
| `today` | the elaborator of `#logic_neg_show`, taken from the source by `today.py`, with a clock | as today |
| `exact` | the record of `valueReply` or `anyReply`, reduced to data by `Meta`, without smart unfolding | one equation: the function's reply is this record |
| `core` | the same | the same equation, but a record that names no rule left out doesn't say that there is none. Today's command doesn't confirm that either |

Nothing here comes from step M47's branch as an import. The function that makes the record, the changed parts of the controls and the script are written after its model.

## Requests

- **Client:** the 216 requests of step M33 (`scripts/m33/Client.lean`, by `corpus.sha256` there), through their own generated commands, with the run `⟨0, defaultSchedule, 2⟩`.
- **Generated:** 63 of the 151 generated requests of step M33's sample (`keys.tsv`): the 19 that today's command couldn't show in step M47, and every third one of the others. Only the choice comes from step M47, and no time.
- **Large:** `sum2` with inputs up to 30,000 (`large.sh`).

## Measures

1. **Answers.** The message of each arm, compared byte for byte.
2. **Controls.** On each client request one part of the record is changed: the value, the source of the result (its private numbers, its law, or the rule), the status, the cuts, the explanation, the rule left out; the explanation or the rule isn't mentioned; and **each other explanation that is true of the same answer** takes the place of the displayed one. Each is put to the kernel as `exact`, as `core`, and as `valid` (each part is true).
   - `exact` must refuse every changed record. `core` must too, except where only the rule left out isn't mentioned.
   - `valid` must accept every other true explanation and everything that is only left out, and refuse a changed value, source, status or cut.
   - Each way must accept the record as it was.
3. **Time,** in microseconds, for the whole command and for its steps. The client requests run in one process, three times, with the order of arms turned by one each time and the order of files reversed in the second; the median of three counts. The generated ones run once, each in a new process.
4. **Limits.** The client requests once more with Lean's default heartbeat limit (200,000): which arm still shows which request?
5. **Regressions:** each client request where an arm is more than 100 ms slower than `today`.

**Limits:** 120 s for a process, `maxHeartbeats` 0 but for measure 4, one job (`-j1`), the package's match setting, and the recursion depth that `#logic_neg_show` sets itself. A request that isn't read, or is over the limit, is counted apart.

## Rule for the advice

Recommend an arm in place of today's confirmation if all of these hold:

1. Where both show something, the message is the same, and the controls end as required.
2. It shows every client request that `today` shows, also under the default limit.
3. The median time of the whole command over the client requests falls by at least a fifth.
4. No client request loses more than 100 ms (median of three).

If both arms pass, prefer `exact`, which says more. If 4 alone fails, name the requests and the cause.

## Changes after this was fixed

- **More runs where an arm lost time.** Three runs of a slow request differ by more than the 100 ms of the rule. So each client request where the median of an arm was over 30 ms above today's ran eight more times (`repeats.tsv`). For these requests, measure 5 takes the median of all eleven runs.
