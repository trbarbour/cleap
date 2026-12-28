# Protocol of step M166A: the public command before and after

Written before the counted runs. `#logic_neg_confirm` has step M166's check on rows without zeros for all evidence (Tim, 28 December 2026). Two comparisons, one after the other, on a machine that does nothing else.

## 1. The same answers where checks stop

Step M139A's 37 requests, run by its unchanged `scripts/m139a/Runs.lean` in a checkout of main d131e82a and here: right and wrong evidence at public numbers from 1 to 1,000,000,001, chains of up to 400 lines, a request about one value, numbers that are a computation, and a limit of 100 heartbeats. The kernel's check stopped in 25 of them. Step M166 didn't measure these.
The checkouts take turns (before, after, after, before), with three counted runs a turn.

`answers.py` checks:

1. The same requests are accepted, each with the same theorem, the same names of constants and the same axioms. The lemma behind the theorem says something else now, so its statement and proof aren't compared.
2. **Every answer keeps its words**, except that "undecided" may become an answer, if it is right. An answer that becomes "undecided" is a failure.
3. No right evidence is called refused, and none that is wrong is accepted.
4. No request takes 100 ms longer at the median. A request that does is run again with `ONLY`, twice.

## 2. The time under ordinary limits

`scripts/m166/Runs.lean` in the mode `public`: `#m159_before`, which has the former check, against `#logic_neg_confirm`, in one process and in turns, after one run that isn't counted.

- *Long*: the 62 dense and progressively filling requests of step M159, the bakeries of 28, 45, 70 and 91 days and 5, 7 and 9 exams, five rounds.
- *Short*: step M159's 623 derivations with 1 to 15 lines, three rounds.

Conditions: the same message, theorem and axioms, also with line 0 wrong and with the last line wrong (the run ends at a difference); the long bakeries and exams from 45 lines on together at most 0.85 of the time before, the dense ones together at most 0.90, the short ones together at most 1.02; every median that is 100 ms slower is named, and so is every request that needs more heartbeats.

**Expected** from step M166: about 0.75, 0.78 and 0.96, and 8 of the 685 dense and short requests with up to 3.7% more heartbeats.
