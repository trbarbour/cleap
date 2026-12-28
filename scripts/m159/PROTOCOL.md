# Step M159: what is measured, fixed before the counted run

Brief: `doc/TASK-LEAN-AFTER-1201.md`, M159. Base: c0e7d49f9158c8249a417565d5e62a1fa2ca18a7. No command, limit or default changes.

**The question.** Step M150's packed check is faster on long evidence with many zeros, called by itself. What is left of that inside a whole confirmation command?

**The commands**, on the same evidence as text, in today's syntax:

- `today`: `#logic_neg_confirm`;
- `packed`: `#m159_confirm`, where the kernel always packs (step M150's `packed-raw`);
- `picked`: `#m159_picked`, where it packs only if at least half of the numbers in the lines are 0.

**The rule of `picked` is frozen here.** It comes from the trial below. It isn't changed after the counted run, whatever that says.

**The requests.** Each is a query whose guards are the rows, in the form that `#logic_graph` writes. The program reads the rows back from the query and compares.

- *first*: the ones of the trial, `made.py first`: bakeries of 10 to 84 days, 5 and 7 exams, 16 dense ones over 8 to 64 unknowns, 4 that fill up line by line;
- *held out*: `made.py held`, never run before this was written: bakeries of 14, 45, 70 and 91 days, 6 and 8 exams, 20 dense ones over 6 to 80 unknowns, 3 that fill up;
- *short*: from step M141's 1,970 derivations with 1 to 15 lines, each third one, without the 99 of the trial;
- the bakery of step M121, a query of `#logic_graph` itself with a public number.

**The times**, each three times in an order that rotates, compared at the median: parsing; the whole command, from its syntax to its message; and apart from these runs the parts: the request, elaborating the evidence, the kernel's check, the rest. Once each: the whole command with line 0 wrong and with the last line wrong. For the short ones the whole command and the check.
The limits are off, so that slow requests can be compared. Then once with Lean's usual limits: which requests are accepted.

**The memory:** the peak of a process that runs one command, less one that only declares the query, for the bakery of 91 days, 8 exams, and the dense one with 80 unknowns and no zero. Three processes each, the median.

**What has to be the same:** the message without the command's name, the statement of the theorem and its axioms. A difference ends the run.

**A version is worth proposing** by step M150's thresholds, now for the whole command with parsing: on each bakery and exam request with 45 lines or more, held out ones included, at least 10% faster; and the short ones together at most 2% slower. Every request that is 100 ms slower at the median is named.

**The trial**, on the first set and 99 short ones: the whole command by `packed` took 0.75 to 0.83 of the time on the bakeries from 28 days on, 0.79 to 0.81 on the exams, and 1.00 on the short ones. The dense ones took 1.06 to 1.24, and the ones that fill up 1.00 to 1.13. Sorted by the share of zeros in the lines, all with half or more were at most 1.00, and nearly all with less were slower. So the rule has one half.
**Expected:** `picked` passes both thresholds, and has no loss of 100 ms that isn't scatter.
