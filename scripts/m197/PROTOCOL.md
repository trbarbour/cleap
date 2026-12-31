# Step M197: heartbeats for the check of a found result, fixed before the run

Base: 001d87805 (#1569), with steps M186A, M193A, M194A and M190A in the command. An alternative may use all that is left of the fast way (a quarter of the heartbeat limit), and never less than an equal part. The check of a result that its search finds has what the search left of this part. A search can't be stopped, so after one that used up
its part nothing is left, and the result is dropped.

- `command`: `#logic_neg_find`.
- `left`: the private copy `M197Found.respond` with the command's rule, and a note of each part.
- `share`: the same with **the one allowance of this step**: the check may use all that is left of the fast way, and never less than an equal part, `max (limit - used) (limit / alternatives)`. Each search and the joint check of "no result" have this rule already. No other allowance is tried.

`share` never gives a check less than `left` (`left_le_share`). It can still lose something: a check that fails uses more than now, and later alternatives and the table get what is left. So this is counted.

## Known before this was written

Step M193, section 5, on the command of its time: 14 requests at 20,000, 18 at 10,000 and 6 at 5,000 have no answer because a found result wasn't checked. Nothing was run with `share`.

## Requests

222 at most. Limits: step M193A's six, 200,000 (the default), 100,000, 50,000, 20,000, 10,000 and 5,000 thousand heartbeats.

1. **Step M193's 149.** First `command` and `left`, to see if section 5 still holds. `share` runs only after that.
2. **New** (`queries.py`), at an input where no easy alternative has a result. The expensive alternatives are step M186's seven with a result and seven without:
   - `place` (18): the one with the result at the first, a middle and the last of 4 places;
   - `unread` (14): beside an alternative that isn't read, before it and after it;
   - `two` (20): after and before an expensive alternative without a result, and two expensive ones with a result;
   - `table` (7): only an unread alternative has a result, so only the table can find it;
   - `both` (7): an unread alternative has a result, and so has an expensive one;
   - `value` (7 at most): one number is asked for, which the command finds without a limit (`values.in`, by `draw`).

Tests (`Cleap/Tests/M197Tests.lean`): an interruption at each search and at the check of a found result, heartbeats used up in each, and a check that the kernel stops.

Times: the requests whose reply differs between `left` and `share` at 20,000, at that limit, and 20 others chosen by lot (seed 197) at 20,000 and 200,000; one process, nothing else running, three repeats with the sides in turn, medians.

## What is written down

For each part the heartbeats that it may use, uses, and is over by; the kernel's own count; and the table by itself. Each request without an answer at a limit that has one at a higher limit gets one reason, as in step M193. The bound `run_within` is compared with what each run used. Where a table had a reply with `left`, it is counted if `share` asks it, and if it still has one.

## Rules

- **Stop and tell Tim first** if a reply is wrong, if `share` loses a reply or changes a verdict, or if `left` has another text than the command at the default limit.
- `share` is worth proposing if it gains replies and loses none. Each gain is named.
- Each request slower by more than 100 ms (median) is named.
- No command changes in this step.
