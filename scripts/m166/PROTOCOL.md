# Step M166: what is measured, fixed before the counted run

Brief: `doc/TASK-LEAN-AFTER-1258.md`, M166 (PR 1314). Base: be9e3a710e05983cd126d2d6187236abf04083e6. No public command, limit, default or form of evidence changes.

**The question.** Step M150's packed check still makes every row of the request with all its zeros and then leaves them out. What does it save to make the row without zeros from the guard itself?

**The ways**

- `today`: `#logic_neg_confirm`, unchanged;
- `picked`: `#m159_picked`, step M159's rule, the rows made as today and then packed;
- `rows`: `#m166_confirm`, the same rule, the rows made directly;
- `packed` and `made`: the kernel's check of `picked` and of `rows` without the rule, so that dense evidence is packed too. Only as parts.

**What is timed**, under Lean's ordinary limits, on a machine that does nothing else, in five rounds with an order that turns, after one run that isn't counted:

- `whole`: the command from its syntax to its message (`today`, `picked`, `rows`);
- `check`: the kernel's check of the evidence inside the command, for all five;
- `construct`: the kernel makes all rows of the request, today's packed or the new ones, and adds up the numbers in them. This is the initial construction;
- once each: line 0 wrong, and the last line wrong (`whole`);
- `refs`: 0, 32 and 128 more lines that each repeat one row of the request, once always row 0 and once the rows in turn. This is the cost of a guard that is named again;
- the peak memory of a process that runs one command, less the one that only declares the request (`load`), three times each.

**The requests**

- *long*: bakeries of 28, 45, 70 and 91 days, 5, 7 and 9 exams; dense controls `dense-24-10`, `dense-48-100`, `dense-80-35`, `dense-72-90`, `dense-64-50`;
- *short*: step M159's 623 derivations with 1 to 15 lines, three rounds;
- *refs*: `bakery-45`, `exams-6`, `dense-24-35`;
- *memory*: `bakery-91`, `exams-9`, `dense-80-35`.

**Conditions**

1. The same message, theorem and axioms from the three commands, everywhere. The run ends at a difference.
2. Worth having: on each bakery and exam of 45 lines or more `rows` takes at most 0.95 of the time of `picked`, and on the short ones together at most 1.02.
3. No dense control where `made` takes more than 100 ms longer than `packed`.
4. No more memory than `picked`, but for 5%.
5. Every median that is over 100 ms slower than `today` or `picked` is named.

**The trial** had `bakery-10`, `bakery-45`, `exams-6` and `dense-24-10` with two rounds. It gave 0.65 to 0.80 for `construct`, and about 0.9 to 1.0 for `whole` against `picked`. **Expected:** 1, 3, 4 hold; 2 holds on the exams and may fail on the bakeries, where the rows are a smaller part of the command.

## Without the rule

**Added while the counted run was going on, after its dense controls.** There `made`, which packs every derivation, took about 0.6 of the time of today's check on dense evidence, where step M159's `packed` was slower than today's. The rule exists only because of those dense ones. So one more command has no rule, `#m166_always`, and is compared with today's (`always`): the whole command, the kernel's check, and the heartbeats of the command until the check ends.

- *Requests*: every dense and progressively filling one of step M159 (62), five rounds; and the 623 short ones, three rounds. On the bakeries and exams it is the command `rows`, because the rule packs those.
- *Depth*: the smallest `maxRecDepth` of each command on nine requests of every kind, added last.
- *Conditions*, fixed before this run: the same message, theorem and axioms; the dense ones together at most 1.00 of today's time and none more than 100 ms slower at the median; the short ones together at most 1.02; **no request needs more heartbeats than today**, since that would be an acceptance lost at a limit.

**Since step M166A** the command that is called `today` here is `#m159_before`, because `#logic_neg_confirm` has the check of step M166. The recorded runs used `#logic_neg_confirm` as it was then.
