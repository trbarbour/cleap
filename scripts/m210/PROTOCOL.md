# Step M210: when can the second search not help, fixed before the held-out run

Base: 9e46dd615 (#1636). `M182Retry.look` makes a small second search after a missed division. It differs from the first search in four ways: sums of the rounds may have 1,024 bits and not 128, easy facts are divided first, it gets the guards as they were written, and its counts are
smaller (500 steps, 300 divisions, 40 facts, not 2,000, 1,000 and 60).

**The rule on trial** is `M210Same.quiet`: skip the second search if the first one refused no sum, no guard has a common divisor, the order moves no guard that a divisor is tried on, and the guards ask for more divisions than are allowed. `M210Same.quiet_only` proves that the first three
differences can't matter then. The fourth is not covered.

## Seen before this was written

- The questions of step M189A's `any` and `value` and of step M199's desks, with a copy of the command that prints them (`trace.patch`): 1,722 different ones, of which 137 reach the second search. It answers 107. The rule skips none of the 107, and 14 of the other 30.
- 2,240 random questions (seeds 1 to 3, families `eq`, `band`, `two`, `mix`), of which about 370 reached the second search. A weaker rule without the condition on common divisors skipped five that have an answer. **So a lossless rule isn't expected.** The held-out run measures how often the proved
  part holds and how much the fourth difference finds.

## Held out

Nothing of this was run before the protocol was committed.

1. **`eq`, `band`, `two`, `mix`**: 4,000 random questions, seeds 21 to 24.
2. **`common`**: 600 questions with guards times 1,301, 2,203, 4,507, 7,919, 9,973 or 12,007. None of these divisors is in step M199's desks. Half of them have a guard with constants off the multiples.
3. **`behind`**: 600 questions with a hard equation in front of two easy guards that need a division.
4. **`wide`**: 600 questions with coefficients of 40 to 60 bits, whose sums are refused.
5. The requests of steps M180A and M188A, traced with the same copy. Their gains from step M189A are among them.

## Asked of each question

The first search's end; whether the second one is made; what it answers; the rule; and for each question that the rule skips, the second search's order and long sums **with the first search's counts**.

## Rules

- The proof is wrong, or the program doesn't run what it speaks of, if one skipped question has an answer with the first search's counts. Then stop.
- **One skipped question that the second search answers refutes the rule** as a rule that loses nothing. It isn't proposed then, whatever it saves.
- One known gain that is skipped does the same: step M189A's better lines and step M199's twelve new answers. The desks are given by the lines of `scripts/m189a/data` and `scripts/m199/data`.
- An answer of the second search that is wrong (judged by its evidence: a point is put in, and "no" is compared with an exact solver where one is installed) is reported to Tim at once.
- No times are measured. What the rule would save is read from step M199's heartbeats.
