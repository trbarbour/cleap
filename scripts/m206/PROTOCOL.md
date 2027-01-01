# Step M206: a check that reads only the rows that a line asks for, fixed before the counted run

`#m206_lazy` differs from `#logic_neg_confirm`, as it is since step M203A (**now**), only in how the kernel finds a row or a line. **before** is `#m203_before`, the command until step M203A. **again** is the public command a second time, as a control. The base is M203A's code.

**Seen before**, on six requests, for the kernel alone: a wrong first line took as long as before step M203A, and right evidence 2 to 13% longer than now. The first version recursed deeper with each row that it passed, and is corrected (`M206Tests`).

The commands take turns in one process under Lean's ordinary limits, after one round that isn't counted, from syntax to message. The run ends at any difference in message, statement or axioms. The requests are step M203A's.

- *long* (13) and *new* (8): four rounds. *dense* (62): three. *short* (623): three.
- *wrong*: long and new, with the first, the middle and the last line wrong. Three rounds.
- *large* (6), once.
- *parts*: long and new, the check with its heartbeats, once. *depth*: long and new, the least recursion depth.

Conditions:

1. The same answers everywhere.
2. **A wrong first line**: no median over 100 ms slower than *before*. That includes the seven requests which step M203A made slower: 10, 9 and 7 exams, 100 days, 8 exams, 110 and 82 days.
3. A wrong first or middle line: together no slower than *now*.
4. Right evidence, and a wrong last line: together at most 1.05 of *now* in each set, and no median over 100 ms slower.
5. The least depth is at most 1.25 of *now*, or under 100.

Each request that breaks a condition is named. **If 4 fails and 2 holds, the step reports a trade, and doesn't recommend a change by itself.**

Budget: an hour and a quarter.

## The mixed form, added after the first run and before its own

The first run broke condition 4: right evidence took 1.086 of *now* together in *long*, and one median was over 100 ms slower. `#m206_mixed` looks rows up in the list for the first 16 lines, and makes step M203's trees only for the lines after them. So no line is checked twice, and right evidence should cost what it costs now. The number 16 is a choice, and no other was tried. Short requests have 1 to 15 lines, so for them it is the first form.

A second run has *now*, *again* and *mixed*, and *before* where a line is wrong, with the same requests, rounds and conditions. But a wrong **middle** line can be noticed as late as *now*, where 16 lines aren't enough to reach it.

## Repeated after the second run

With the last line wrong, `mixed` was over 100 ms slower for 7 exams, 100 days and 110 days, in each of three rounds. Those three requests were run again for eight rounds: `repeated.tsv`, by `M206_WAYS=now,again,mixed` and `wrong:last:8`, where `last.in` has the three.
