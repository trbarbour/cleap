# Protocol of step M100: what each part of confirming a reply costs, and whether a rule can choose the way

Brief: `doc/TASK-LEAN-AFTER-867.md`, M100. Base: main with steps M65, M67, M81 and M81A (PR 913). No part of the command changes.

Written before the comparison, and after one trial round of the arms `whole`, `evidence` and `run` over the 29 open client requests (`pilot.tsv`). The two rules below were made from that round.

## Arms

An answer is elaborated once. Each arm reads and confirms that same term, with `Meta`'s caches empty at its start.

| Arm | Read | Evidence that no rule is left out |
| --- | --- | --- |
| `whole` | the whole record | none: one equation with the whole reply |
| `evidence` | without the rule left out | searched for always (step M81) |
| `run` | the same | never searched for: the kernel runs the look at other rules |
| `skip` | the same | fractions are searched for only where they can matter (`idle`) |
| `small` | the same | as `run` where fractions can't matter or there are fewer than two guards, else as `evidence` |

Where the kernel refuses, or a rule left out is foreseen, the whole record follows, and its cost counts.

## Parts

Construction (elaborating the answer, and reading the record), the search for evidence (the look for a parity, the fractions), the replay by the kernel, and the message. The kernel is also given each
proposition by itself.

## Requests

1. **Client, open:** the 29 of step M33's 216 whose status isn't an answer (`open.txt`). Three rounds, the order of arms turned by one each round. The rules were made here.
2. **Client, answers:** the other 187, one round. There is nothing to choose there.
3. **Held out:** the 13 open ones among step M65's generated requests (`keys.tsv`). They weren't run in the trial. Heartbeats only, so several run at once.
4. **Against the rules:** five requests of `Cleap/Tests/M100Tests.lean` (`clients.txt`), made to be hard for them: one guard and a hidden rule, and up to eight guards on four numbers.

## What counts

- **Heartbeats** decide: what is allocated, also by the kernel. They repeat to within 0.1%, where times differ by up to a quarter (step M103). Times are given beside them.
- **The best choice there is:** for each request the cheapest of `whole`, `evidence` and `run`. No rule can gain more by choosing between these.
- **A rule is proposed** if all messages are the same, no request costs over 3% more than with `evidence`, and all open requests together cost at least 5% less.
