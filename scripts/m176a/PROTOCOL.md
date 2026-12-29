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

Three of the 13 long requests were over 100 ms slower where the evidence is left to Lean. Repeated as condition 4 says, the times scattered by up to 30% and pointed both ways. So I also counted the instructions of a process that runs one such command (`instructions.tsv`), for two of the three and for the smallest long request. `run.sh` does this for all three. The records are from a program with the same command and evidence, before the mode was added to `Runs.lean`.
