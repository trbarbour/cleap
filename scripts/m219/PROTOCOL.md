# Step M219: what is asked, and when the trial has failed

Written before the run with seed 2. Seed 1 (six queries) was used to repair the harness and the reading: at first all `Bool` unknowns were taken at once, and a name that is used only in a branch stayed unread. A run with seed 2 had been started before that change. It was stopped and deleted, and nothing of it was looked at.

**Question.** Does a reading with a case for each value of a `Bool` unknown give right answers about a query with a `match` on it, and how many questions does it answer that are open without it?

**Queries.** `measure.py` makes them from a seed: one or two `Bool` unknowns, an unknown number `x`, and a name `y` whose value has a `match`, often with a guard in a branch or with unknowns of its own, one of them sometimes called `a` like the one outside. Then up to two
guards and a sum, a `match` or a choice. Names are used again on purpose. Seed 2 makes 40 queries and is run once. No query is dropped after it was seen, except those without any `match`, which the program leaves out before.

**Requests.** For two pairs of inputs from 0 to 6: any result, one number that is a result, and one that isn't. Where there is no such result, the change of one input is asked for too. Each number that a line names is asked again on the same query.

**Truth.** `results` goes over the values of each unknown in a loop. It gives each name one value, and knows nothing of alternatives, cases or moved guards. A line about a change is compared with all numbers up to 24 of the input.

**A fault** is a result that there isn't, a number given as a result that isn't one, "no result" where there is one, another result than was asked for, a number that is said to be enough and isn't, an "exactly" that isn't the nearest, or "no number helps" where one does. One fault means that the trial has failed.
An open answer is no fault. It is counted.

**Times** are of one run on a shared computer, and only give the size. No comparison is made with them: today these queries can't be asked at all.

## After seed 2

The run with seed 2 had 18 faults in 216 requests, all about results that the truth denied. **The truth was wrong.** In each of those queries a name has no possible value and isn't used. The language is lazy, so such a name does no harm, as `Derives.let_iff` says with `⊥`. `results` evaluated every name. It now
lets a name have no value, which matters only where the name is used. The records of seed 2 were judged again. Since the truth was changed after a look at them, **seed 3 is the held-out run**: 40 new queries, with this truth, the same rules, and the same command. It is run once.

After seed 3 a review found that the number in a reply to "any result" wasn't compared with the truth. Now it is. The records of all three seeds were judged again, and nothing changed.
