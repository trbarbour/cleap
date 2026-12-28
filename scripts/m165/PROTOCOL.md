# Step M165: what is measured, fixed before the counted run

Brief: `doc/TASK-LEAN-AFTER-1258.md`, M165 (PR 1314). Base: be9e3a710e05983cd126d2d6187236abf04083e6. No public command, limit or default changes.

**The question.** Step M159 measured the packed check inside a confirmation command with Lean's limits off. Does the gain hold under Lean's ordinary limits (`maxHeartbeats` 200,000, `maxRecDepth` 512), and is anything lost that today's command proves?

**The commands**, on the same evidence as text:

- `today`: `#logic_neg_confirm`, unchanged;
- `selected`: `#m165_selected`, step M159's look at the evidence, and then always today's check. It is the control: what the look costs;
- `picked`: `#m159_picked`, as step M159 left it;
- `uncounted`: `#m165_uncounted`, the same, where the look takes no heartbeats from the command. Only in the runs about limits.

**The requests**

- *long*: step M159's 11 bakeries and exams with 45 lines or more, and its four dense ones that were over 100 ms slower (`dense-48-100`, `dense-80-35`, `dense-80-100`, `dense-72-90`);
- *new*: `more.py new`, never run before this was written: bakeries of 48, 66 and 88 days, and four dense ones over 28 to 76 unknowns;
- *short*: step M159's 623 derivations with 1 to 15 lines;
- *large*: `more.py large`, seen in the trial or chosen by it: bakeries of 120 to 160 days, 10 and 11 exams, a dense one over 160 unknowns.

**Times** (`times`, `short`), under the ordinary limits, on a machine that does nothing else: each request in five rounds, the three commands in an order that turns, after one run that isn't counted. The whole command from its syntax to its message. Once each: line 0 wrong, the last line wrong. The look alone, 20 times.

**Limits** (`needs`, `near`): the smallest `maxHeartbeats` and `maxRecDepth` with which each command accepts, found by halving. Then what each says of right evidence and of evidence with a wrong first or last line, at nine tenths of the smallest limit, one below it, at it, at the largest of the four, one above, and at eleven tenths. The smaller limits need many runs, so this has some of the requests: `near.in`, `needs.in`.
*Large* ones: the heartbeats of each part, and what each command says under the ordinary limits.
`counted`: the largest public number of `M98Client.boxes` that each command confirms, and what it says around that.

**Other ways to write evidence** (`forms`): rows bound by `let`; a zero bound by `let`; coefficients times a number bound by `let`; a derivation that is a definition, an irreducible one, and an opaque constant.

**Conditions**

1. Step M159's thresholds: `picked` takes at most 0.90 of today's time on each long bakery and exam, new ones included, and at most 1.02 on the short ones together.
2. Every median that is more than 100 ms slower is named, for `selected` too.
3. **No lost acceptance**: what `today` accepts is accepted. Under the ordinary limits for every request, and near a limit for `picked` and `uncounted`: a smallest limit that is higher than today's is a loss, also by one unit.
4. **No other theorem**: where evidence is accepted, the statement, the axioms and the message are the same.
5. **No misleading refusal**: right evidence is never called refused, and wrong evidence never gets another line or reason than today's. Where a message tells which limit was met, only its first line is compared, because the place where Lean notices a limit isn't fixed.

**The trial** had bakeries of 10 days, `dense-16-100`, *large* and `counted`. It showed that the look takes about three objects for each number, and that `dense-16-100` needs 4,419 thousand heartbeats with it and 4,418 without. So `picked` breaks condition 3 there, and `uncounted` was written for it. **Expected:** `picked` meets 1, 2, 4 and 5, and breaks 3 by a few units on dense evidence only; `uncounted` meets all.

## Repeated

**Added after the counted run, for what that run left open.** With five rounds `picked` was at 0.93 on `exams-9`, over the 0.90 of condition 1, at 0.90 on `bakery-50`, and 135 ms slower on `dense-56-50`, where it runs today's check. `selected`, which runs today's check everywhere, scattered from 0.83 to 1.18, so the machine wasn't quiet enough for a limit of 0.90. Those three run again with ten rounds (`again`). The wrong lines had one run each, and in twelve of them `picked` was over 100 ms slower. Those run again with five rounds (`wrong`). Even then the medians of the wrong first line didn't tell a loss from scatter, so the kernel's check alone was timed there, five times on six requests (`check-first`). All results stand in the report, and condition 1 is judged by the first run as well.

**Since step M166A** the command that is called `today` here is `#m159_before`, because `#logic_neg_confirm` has the check of step M166. The recorded runs used `#logic_neg_confirm` as it was then.
