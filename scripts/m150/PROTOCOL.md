# Step M150: what is measured, fixed before the counted run

Brief: `doc/TASK-LEAN-AFTER-1147.md`, M150. Base: 087b1f369ed54d39dcb70968ec6951830119a4de. No command, limit or default changes.

**The question.** Step M141 found that the check of long derivations spends its time on rows as wide as the request, which are mostly zeros, and not on finding lines. What does a sum that leaves the zeros out save? Lines are found as in step M23's check in every way here.

**The ways:**

| | Evidence | Passing over a dense row |
| --- | --- | --- |
| `list` | today's | none: today's check, with today's arithmetic |
| `packed` | today's, each row packed once | a recursive function |
| `thin` | written without zeros | the same, for the rows of the request alone |
| `packed-raw`, `thin-raw` | the same two | written with the recursor of lists |

**The requests:**

- *long*: M141's seven, with 6 to 86 lines, from step M121's corpus, checked against `scripts/m121/corpus.sha256`;
- *dense controls*, made by `dense.py`: 24 lines over 64 unknowns, where 1 in 16, 1 in 4, half, or all of the numbers aren't zero, and all of them over 16 unknowns;
- *short*: M141's 1,970 derivations with 1 to 15 lines, most of them dense.

**The times**, each three times in an order that rotates, compared at the median: parsing and elaborating each form of the evidence as source; the kernel's check by each way; `load`, which is getting the evidence into the kernel; `scan` and `scan-raw`, one pass over each row that the derivation uses, which is the conversion alone.
Once each: the check with line 0 wrong and with the last line wrong. Any answer that isn't today's, with its line and reason, ends the run.

**The memory:** the peak of a process that does one check, less the peak of one that only loads the evidence, for the 56 and 91 days, 7 exams and the full control. Three processes each, the median.

**A way is worth proposing** by M141's thresholds: on the bakery and on the exams, from 45 lines on, reading and checking together get at least 10% faster, and the short ones together at most 2% slower. Every request that is 100 ms slower at the median is named.

**Seen before this was written**, on made requests of the same two kinds with the checks as they are now, two runs each: 28 days 177 ms by `list` and 70 by `thin-raw`, 56 days 800 and 210, 4 exams 178 and 130, 6 exams 1,130 and 705. I had measured the pass by itself too, and chose the recursor for that reason.
**Expected:** the bakery gains most, the exams less because finding the guards takes a share, and the full control loses.
