# Report M210: why the second search also stops, and why no rule skips it safely

Brief: `doc/TASK-LEAN-AFTER-1570.md`, M210. Base: main 9e46dd615 (#1636). Proofs: `Cleap/Bridge/M210Same.lean`, checked examples: `Cleap/Tests/M210Tests.lean`. Protocol, script and records: `scripts/m210`.

## Result

`#logic_neg_find (changing := x)` makes a small second search after a missed division. In step M199's six real losses that search stops as well. I looked for a test that says beforehand "it can't help".

- **A plausible rule loses nothing on all 15,730 recorded questions, and it is wrong.** On 5,800 held-out questions it skipped 385 second searches, and 6 of those have an answer.
- **The reason is that a smaller search can find more than a larger one.** `7x + 10y + 16z = 116` has a solution that the finder reports with five divisions and misses with six, everything else being equal (`fewer_finds`, checked by the kernel).
- What the rule does guarantee is proved (`quiet_only`): the other three differences between the two searches can't matter where it holds.

**I advise against any skip rule.** This one would save two of the six losses, at the price of answers. No command changes, and there is nothing to decide.

## 1. What stops the searches

A copy of the command printed every question that it asks (`trace.patch`). The six commands ask 12 questions with a second search, two each.

**In all six, the first division left out is one of a guard as it is given to the search, not of a derived fact.** Report M199 §3 says otherwise: it concluded that from the common divisors being gone, but a guard without a common divisor is still divided by 2, 3, 4 and so on. So this corrects it.

| `need`, any result | first search: first half | first search: second half | then | second search ends by |
| --- | --- | --- | --- | --- |
| `long_held14` | facts full at the third guard, divisor 52 | 1,000 used up at divisor 952 | facts full | steps |
| `drawn3` | third guard, 52 | 952 | rounds | steps |
| `drawn6` | third guard, 69 | fourth guard, 262 | facts full | steps |
| `drawn19` | sixth guard, 48 | 910 | facts full | facts full |
| `trap1` | third guard, 54 | 950 | rounds | rounds |
| `drawn11` | third guard, 55 | 949 | facts full | facts full |

One long guard fills the 60 places for facts in the first half and uses up the 1,000 divisions in the second. The second search meets the same guard with 40 places and 300 divisions.

**The nine commands with unchanged work never ask for a second search.** So no rule can save anything there.

## 2. The rule

The second search differs from the first in four ways. The rule `quiet` reads three of them off the guards and the first search's barriers:

| difference | can't matter if |
| --- | --- |
| sums of 1,024 bits, not 128 | the first search refused no sum |
| easy facts are divided first | the order moves no guard that a divisor is tried on, and the guards ask for more divisions than are allowed |
| the guards as they were written | no guard has a common divisor |
| 500 steps, 300 divisions and 40 facts, not 2,000, 1,000 and 60 | nothing known |

`quiet_only`: **if the first search has no answer and the rule holds, the second search's order and long sums, with the first one's counts, have no answer either.**

The second row is the new part of the proof. The facts change from round to round, and the rule looks only at the guards. That is enough, because the order matters only until the first division is left out. From then on none is allowed any more, or the search has stopped trying them, and each half
stays so (`over_same`, `first_lasting`, `later_lasting`). With more divisions wanted than allowed this happens in the first pass at the latest (`walk_leaves`).

## 3. Why fewer can be more

Each division that is tried may add a fact. Further facts take places, and they move the corner that the simplex steps reach. The search tests corners for a solution, so with other facts it tests other points. For `7x + 10y + 16z = 116` with two rounds and five facts:

| divisions allowed | 0 to 5 | 6 to 39 |
| --- | --- | --- |
| | solution found | stopped |

It isn't only luck with points. For `2600 ≤ 505x + 597y + 844z ≤ 2606`, `y + z ≤ 18` the second search proves that there is no solution, and the first search misses that with its larger counts (`band`).

So "the larger search has seen everything that the smaller one sees" is false for this finder, and with it every rule that rests on it.

## 4. The measurements

The protocol was committed before the held-out run. Each question was asked of both searches.

| questions | different | reach the second search | it answers | the rule skips | of them answered |
| --- | ---: | ---: | ---: | ---: | ---: |
| step M189A's own requests | 1,186 | 137 | 107 | 14 | 0 |
| step M199's desks, with the twelve new answers | 536 | 0 | 0 | 0 | 0 |
| step M180A's requests | 3,467 | 26 | 26 | 0 | 0 |
| step M188A's requests | 10,541 | 5 | 5 | 0 | 0 |
| held out: random, four families | 4,000 | 702 | 13 | 385 | **6** |
| held out: six new common divisors, 1,301 to 12,007 | 600 | 57 | 0 | 0 | 0 |
| held out: easy guards behind a hard one | 600 | 28 | 0 | 0 | 0 |
| held out: coefficients of 40 to 60 bits | 600 | 53 | 0 | 0 | 0 |

- **The proved part held each time**: none of the 399 skipped questions has an answer with the first search's counts.
- Of the six lost answers all are solutions. Each was put into the guards. No answer of either search is wrong; the solver Z3 agrees with all 1,054 "no" of the held-out questions and of the second searches.
- Of the 13 answers that the second search finds on random questions, 6 come from its smaller counts alone. All 138 answers on the recorded requests fail the rule, so there one of the other three differences may be the cause.
- The recorded requests alone would have confirmed the rule.

**What it would have saved**: `drawn3` and `drawn19`, which step M199 measured at 24% and 33% more heartbeats. The other four fail the rule: `drawn6` and `long_held14` have guards with a common divisor, and in `trap1`, `drawn11` and `long_held14` an easy guard stands behind a hard one. For
`trap1` that is right to say: its eleven siblings are built alike, and the second search answers all of them. No time was measured in this step.

## 5. What isn't shown

- **First unmet obligation**: a condition under which smaller counts find nothing new. For a "no" it would have to follow how facts are pushed out and rounded, and for a solution the very corners that the search visits. I know of no way to tell that costs less than running the second search.
- `refuted` and `band` are at the command's limits and are evaluated, not proved. `fewer_finds` is proved, at small limits.
- The rates are those of these families, not of users' queries.

## 6. To run it

`python3 scripts/m210/measure.py tables scripts/m210/data` prints `summary.txt` again without Lean. The other steps are in the script's first lines. The trace takes about 9 minutes with four processes, and so do the searches.
