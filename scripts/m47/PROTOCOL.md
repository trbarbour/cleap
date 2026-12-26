# Protocol of step M47: reading a reply by running the search

Brief: `doc/TASK-LEAN-AFTER-654.md`, M47. Tree: `790d90cb`. Written and committed before the comparison was run. Before that I had tried the program on five requests, to get it working: two of `M5Client`, `gap` of `M12Client`, `narrow:11()` and `wide:0()`.

## The question

`#logic_neg_show` reads each part of a reply by reduction in `Meta`, and then lets the kernel confirm it. Can the reading be replaced by an ordinary run of the same functions, while the kernel still confirms everything that is shown? What does it save, and what can go wrong?

## Arms

| Arm | Reading | Confirmation |
| --- | --- | --- |
| `today` | the elaborator of `#logic_neg_show`, taken from the source by `today.py`, with a clock | as today: status, cuts, and each explanation by a decision of its own |
| `equation` | the search runs in Lean's interpreter | one theorem: the whole record equals what the function returns |
| `parts` | the same run | one theorem: each part holds, by a decision |

M30's finder isn't used. The search, the table and the messages are today's.

## Requests

- **Client:** the 216 requests of step M33 (`scripts/m33/Client.lean`, by `corpus.sha256` there), through their own generated commands, with the run `⟨0, defaultSchedule, 2⟩`.
- **Generated:** the 151 generated requests of step M33's sample (`cold-table.tsv`). Each system gets the definitions that `#logic_neg_table` makes, without code. No generated command exists for them, so the run whose cuts are shown is that of `sum2` in `M5Client`.

## Measures

1. **Answers.** The message of each arm, compared byte for byte.
2. **Controls.** On each client request, one part of the proposal is made wrong before it is confirmed: the value, the source of the result (its private numbers, its law, or the rule), the status, the cuts, the explanation, the rule left out. Both confirmations must refuse every one that differs from the true record, name the part, and accept the true one afterwards.
3. **Time,** in microseconds. For the client requests all arms run in one process, three times, with the order of arms turned by one each time and the order of files reversed in the second; the median of three counts. For the generated ones each arm runs once in a new process, and the time of a process without a request is recorded beside it.
4. **Steps.** `today`: reading, confirming, and of that the kernel. The others: elaborating the answer, making code for the generated definitions, running, making the statement, kernel.
5. **Memory:** the largest resident size of a process, for the generated ones.

**Limits:** 120 s for a process, `maxHeartbeats` 0, one job (`-j1`), the package's match setting, and the recursion depth that `#logic_neg_show` sets itself. A run over the limit, or one that fails, is counted apart and not left out silently.

## Rule for the advice

Recommend reading by a run if all of these hold:

1. Wherever both show something, the message is the same, and every wrong record is refused.
2. The median time of the whole command over the client requests falls by at least a third.
3. No client request loses more than 100 ms (median of three).
4. Every request that can't be run falls back to today's reading by itself.

If 1 fails, the advice is no. If only 2 or 3 fails, the advice is to use it above a size that the data show. What a run can do that reduction can't, such as end the process, is reported whatever the rule says.

## Changes after this was fixed

The client run came first. These changes came after it, and none of them changes a request, a limit of a comparison, or the rule.

- The controls run in four processes at once, because one process would have come close to an hour. They have no times.
- `m47_show` now gives itself the recursion depth of `#logic_neg_show`. Before, it refused an answer with a requested value of 1,000 while it was still elaborating it. No client request had come to that.
- `Check.lean` was added: the message, the refusals with a clean retry, and the fallback, as a test.
- `steps.tsv` was added after the review of the pull request: in the runs for `client.tsv` and `generated.tsv` the step "run" holds the search, the literal and the message together, and the fourth step is the statement. `steps.tsv` has them apart, in one more run without the kernel. The whole times aren't touched by this.
- Large inputs were tried (`large.sh`), each in a process with a limit of 50 s and 9 GB. They aren't part of the rule.
