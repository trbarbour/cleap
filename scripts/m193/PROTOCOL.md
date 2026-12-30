# Step M193: a reserve for the last check of "no result", fixed before the run

Base: 9af8c3685, with step M186A in the command: an alternative may use all that is left of the fast way (a quarter of the heartbeat limit), and never less than an equal part. If each alternative has a contradiction, the kernel checks all of them at once, and only then "no result" is said.
This joint check may use what is left. A search can't be stopped, so after one that is over its part nothing is left.

- `command`: `#logic_neg_find`.
- `rest`: the private copy `M193Final.respond` with the command's rule, and a note of each part.
- `part`: the same with **the one reserve of this step**: the joint check may use all that is left, and never less than an equal part of an alternative, `max (limit - used) (limit / alternatives)`. That is the rule that every alternative already has. No other reserve is tried.

A reserve that is only kept back from the alternatives isn't tried, because it can be proved useless: once they are over by as much, nothing of it is left (`cut_nothing`).

## Known before this was written

Step M186's records: with the old policy 1, 3, 11 and 4 joint checks were stopped at 100,000, 50,000, 20,000 and 10,000, after searches that were over. A joint check used at most 32 thousand heartbeats, and the kernel at most 2,432 thousand of its own count. Nothing was run with `part`.

## Requests

149:

1. **Step M186's 95**, among them one expensive alternative at the first, a middle and the last place of 2, 4 and 8.
2. **New** (54, `queries.py`, seed 193), all with "no result" as the right reply, and the expensive alternative at the first, the middle and the last place of 3 or 6: 12 traps that need the second search, and step M186's `held6` to `held11`.

Limits: none (0), step M186's five (200,000 to 10,000), and 5,000.

Tests: an interruption at the joint check, heartbeats used up there, and a check that the kernel stops (`Cleap/Tests/M193Tests.lean`).

Times: the requests with "no" as the right reply, at 200,000 and 20,000, one process, nothing else running, three repeats with the sides in turn, medians.

## What is written down

For each part the heartbeats that it may use, uses, and is over by; the kernel's own count in the joint check; and the table by itself. Each request that has an answer without a limit and none at a limit gets one reason: the request wasn't read, the joint check was stopped (and by which count), a find wasn't checked, or a search ended at a limit of its own.

## Rules

- **Stop and tell Tim first** if a reply is wrong, if `part` loses a reply or changes a verdict, or if `rest` has another text than the command at the default limit or without one.
- `part` is worth proposing if it gains replies and loses none. Each gain is named.
- Each request slower by more than 100 ms (median) is named.
- No command changes in this step.

## Changed while the runs were going

- **Without a limit, the queries with four or more alternatives and a search that stays open are left out.** Their table takes minutes for each side, and the brief asks for the five limits and 5,000. There is never a joint check in them. Whether they have an answer without a limit is taken from the default limit, and then from step M186's record.
- The first run ended because the machine had no memory left, with other work beside it. It went on from the files that were finished. No result had been read before, apart from how the joint checks of the first 27 queries ended.
