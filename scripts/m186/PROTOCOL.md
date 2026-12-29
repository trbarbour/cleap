# Step M186: what each alternative spends, fixed before the run

Base: 792233c3. `#logic_neg_find` gives its fast way a quarter of the heartbeat limit, and each alternative of a query with choices an equal part of that (`M178Find.withPart`). A search can't be stopped: what it used is noticed after it.

`command` is `#logic_neg_find`. `equal` is the private copy `M186Shares.respond` with the same policy and notes of every part: allowed, used, time, how it ended, and what the kernel used of its own count. `remaining` is the copy with one other policy:
an alternative may use all that is left of the fast way, and never less than its equal part.

## Seen before this was written

Six requests of `yes`, `no` and `open` with four alternatives, at 200,000, 50,000, 20,000 and 2,000. There `equal` spent what the command did. At 50,000 it dropped a point that had been found, because 4,500 were used of a part of 3,125, while 6,300 of the
fast way's 12,500 were left. **That is why another policy is tested at all.** `remaining` kept the point. No policy could change a search, only whether its find is still checked.

## Requests

95, all with a public input `need`. An easy alternative asks for a number from `need` to 5, so it has a result at 4 and a contradiction at 6. Slow ones are requests of step M182 with the longest searches (`slow.in`).

1. **One slow** (48): `yes`, `no` or `open`, among 2, 4 or 8, at the first, a middle or the last place, at 4 and at 6. The place is the order of the choice's arguments.
2. **All slow** (9): each alternative the same slow one.
3. **Tests** (4): `stops` at 4 and 6, `halts` at 5 and 6 (step M178).
4. **Held** (34): 17 other slow ones, among 4 and 8, at a place by lot, at 6. Not tried before.

Limits: none (0), 200,000 (the default), 100,000, 50,000, 20,000 and 10,000. Cancellation is a test in `Cleap/Tests/M186Tests.lean`: at the start of each part.

Times: the requests with four alternatives and the tests, at 200,000 and 50,000, one process, nothing else running, three repeats, medians.

## Rules

- **Stop and tell Tim first** if a reply is wrong, or if `equal` has another text than the command at the default limit or without one. At small limits a difference is listed: there a few heartbeats decide where Lean stops.
- `remaining` is worth proposing only if it loses no reply at any limit, and gains some. Each gain and loss is named.
- Each request slower by more than 100 ms (median) is named.
- No command changes in this step.

## Changed after the freeze, before the times

At 200,000 only the requests that the searches decide are timed. For the others the policies had spent the same number of heartbeats, and the table takes half a minute each time.
