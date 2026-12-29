# Step M176A: what is measured, fixed before the counted run

Tim chose on 29 December 2026 that `#logic_neg_confirm` reads written-out evidence directly, on the result of step M176. `run.sh` compares the command now with `#m176_before`, the command as it was, on the same text, under Lean's ordinary limits and on a machine that does nothing else. `scripts/m176/Runs.lean` runs it, in turns, after one round that isn't counted.

**The requests**

- *long*: 13 of step M176's: its seven *known* ones, and `bakery-100`, `exams-10`, `dense-28-8`, `dense-56-40`, `dense-90-95`, `fill-26-25`. Three rounds;
- *short*: all 623 with 1 to 15 lines. Three rounds;
- *limits*: step M176's eight that grow, one run each;
- *stops*: step M139A's 37 requests where checks stop or are refused at large numbers, the answers only.

**What is timed**, from the text to the message: right evidence (`whole`); the long ones again with a call as their last word, so that the command reads everything and then leaves the evidence to Lean (`left to Lean`); one run each with line 0 wrong and with the last line wrong.

**Conditions**

1. The same messages, theorem and axioms everywhere. One exception is known from step M176: where both refuse, the reason that can't be read may quote another of Lean's limits. Each one is recorded.
2. At most 0.75 of the time before on each bakery and exam from 45 lines on, and at most 0.90 on the short ones together.
3. At most 1.03 of the time before on the evidence that is left to Lean, together.
4. No median more than 100 ms slower. What is slower is repeated in three more processes, and reported in any case.
5. In *limits*, nothing that was accepted is lost.
6. In *stops*, the same answers.

## Added after the counted run

**The records are of a second run.** After the first one (its records are in commit 450c3a06), Lean's server showed that an editor had lost the types and descriptions in written-out evidence. The reader now gives them, so everything was measured again.

Conditions 3 and 4 failed in this run, and the machine's times scattered by a third and more. So these were added, as the review in PR 1440 asks:

- *paired*: the 13 long requests, right and left to Lean, in eight rounds in two processes. The way that comes first alternates (`paired.tsv`);
- *more*: 20 more pairs for the three requests that were slower in those pairs, left to Lean (`more.tsv`);
- the instructions of a process that runs one command whose evidence is left to Lean, for five requests (`instructions.tsv`).

After the paired rounds, and before *more*, the reader got the check for redefined notation. It looks up seven kinds of syntax once for each command whose evidence is written out, so evidence that is left to Lean doesn't reach it. The times of right evidence were not repeated for it: the check takes 0.01 ms.
