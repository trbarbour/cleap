# Report: step M143 (requested values of sums)

27 December 2026 · brief: `doc/TASK-LEAN-AFTER-1147.md`, M143 · base: main 087b1f36, Lean 4.36.0 · code: `Cleap/Bridge/M143Flat.lean`, `Cleap/Bridge/M143Sums.lean`, tests `Cleap/Tests/M143Tests.lean`, `scripts/m143/` (`PROTOCOL.md` was fixed before the runs, its changes are listed there) · trace: `doc/trace/M143.md`

**"Can Ada work seven hours in all?" now has an answer: yes, with a plan. Nine hours are excluded, with the six constraints that conflict.** Each takes about a second, where both commands of today give up after four.

**All 49 requests that `#logic_neg_find` left to the table for want of an equation are answered by the search, four times as fast. But only one of them is a new answer**, since the table had answered the other 48. The gain in answers is with larger queries: 59 of 80
sums that no step had asked, and Ada's hours. No answer is wrong or lost, and no request is slower by more than 100 ms.

**The two rows alone weren't enough.** They answer sums of two numbers. A total of three or more is written in the source with `let`, and no reader of the library takes that for a sum (section 2).

This is a study. No command, rule or table uses it.

## 1. What is answered

| Requests | | found by the search: today / here | with an answer: `show` / `find` / here | new answers |
| --- | ---: | --- | --- | ---: |
| **The 49 fallbacks** (37 different) | 49 | 0 / **49** | 48 / 48 / 49 | **1** |
| 14 more in later files (10 different) | 14 | 0 / 14 | 11 / 11 / 14 | 3 |
| Ada's hours in all: 0 to 10, and 7 and 9 with everything times 4 and 10^9 | 15 | 0 / 15 | 0 / 0 / 15 | 15 |
| Held out: five queries, 80 values | 80 | 0 / 80 | 21 / 21 / 80 | 59 |
| Held out: a sum in a choice | 9 | 0 / 0 | 9 / 9 / 9 | 0 |
| The other 250 texts of the files | 250 | 200 / 201 | 206 / 238 / 239 | 1 |

- **The new answers in the files**: `pinnedSum` at 1, `spare` at 3, `far` at 5, `partBare` at 9 and `twiceOnce` at 5. All five are "excluded".
- **Nothing else changes.** 249 of the last 250 replies are the same data, evidence included. The requests that supply an answer, ask for every rule, have an undefined input or a choice go to the table as before.
- **Right**: the 80 and the 9 agree with trying all numbers, Ada's 15 with step LU3's count of her plans. Every derivation was replayed in Python.
- **The tables of the held-out queries are mine.** I gave each the rules that fit such a query. Better chosen rules might have answered more than 21.

An impossible value beside possible ones: `a + a + 1` with `1 ≤ a` is 5 and 7 and never 6. Coins of 3 and 5 make 23 with 5 or 7 coins and not with 6.

## 2. Why Ada's question needed more

`a + b` is one term in the source language. `a + (b + c)` isn't: an argument that is itself a sum is bound first, `let t := b + c; a + t`. The recogniser of step M5 reads only the first form, so `#logic_neg_find` says "the query isn't a plain list of guards with a sum as its
result". The review expected step M56's rows to answer the question. They can't by themselves.

`M143Flat.flat` rewrites the result as one plain sum and leaves the rest of the query as it is. `flat_derives` proves that the results are the same, at every input. So the existing search and its proofs apply, and no old reader changes.

**A user can already ask it today**, since the query for it has to be written anyway: give the total a name, say in a guard what it is, and return the name.

```
let total : N := free
… atom!(aMon + aTue + aWed + aThu = total) &> total
```

`#logic_neg_find` answers all 15 of Ada's questions in this form (`scripts/m143/Total.lean`), and names one more guard in its conflicts. This could go into the guide now, whatever becomes of this step.

## 3. What is proved

- **`valuePair_iff`**: at numbers that satisfy the guards, the two rows hold exactly when the query's term gives the requested number there, at the actual input.
- **`derives_iff`**: so the requested number is a result of the original query exactly when some numbers satisfy all rows. `M143Tests.no_even` uses it from outside: `a + a + 1` is never even, whatever the input.
- **What the kernel checks** in a reply is about the original query. An exclusion names one number and says nothing of others.
- **Wrong evidence**: 2,752 verdicts of the kernel, on each answer changed in up to nine ways and put to the other requests of its query. All agree with the replay, in both directions. In the tests the evidence against 6 is refused for another coefficient in the result or in a guard, another input, another value, and
  for "any result".

Axioms: `propext` and `Quot.sound` at most.

## 4. Times

Whole commands, one Lean process and nothing else running, medians of three. In ms:

| | `show`: median, most | `find` | here | sums over the set: `find` / here |
| --- | --- | --- | --- | --- |
| 37 different fallbacks | 172, 5,167 | 177, 5,277 | **107, 160** | 16.7 s / **4.1 s** |
| 10 later ones | 160, 392 | 166, 402 | 114, 226 | 2.3 s / 1.2 s |
| 80 held out | 402, 1,871 | 398, 1,778 | 130, 167 | 37.0 s / 10.2 s |
| 9 with a choice | 316, 474 | 319, 482 | 327, 503 | 3.1 s / 3.2 s |
| Ada, 7 and 9 | 3,836, 3,852 | 4,014, 4,177 | 1,056, 1,120 | 8.0 s / 2.1 s |

- **No median is more than 100 ms above today's.** The search does a seventh of the table's work in heartbeats on the fallbacks.
- **The cost is with the choices**: such a request is read once more before it goes to the table, 3% more heartbeats.
- `find` run twice differs by less than 2% over each of the first four sets, and by 2% for Ada.

## 5. Limits

- **A sum of numbers, not every expression.** A result that computes something else, or that stands inside a choice, still goes to the table.
- **Only for requested values.** `flat_derives` would do the same for "is there any result" where the result is a total of three numbers. Today such a request goes to the table. I didn't measure it, since the brief is about values.
- **The question still needs its own query**, with all its guards again. That is the larger part of what LU3 found missing.
- Sums inside guards were always read, and nothing changes there.

## 6. If the command were to learn this

The search would be tried with `sum` where it now gives up for want of an equation or of a sum, about 25 lines in `NegFind` and the two modules of this step. Messages keep their form. **I recommend it**: it is faster wherever it applies, loses nothing in 432 requests, and answers totals, the
largest gap in both clients. It changes a public command, so it is Tim's decision.

## 7. Reproduce

```sh
lake build Cleap.Tests.M143Tests
cd scripts/m143 && lake build && cd ../..
python3 scripts/m143/measure.py typed /tmp/m143 && python3 scripts/m143/measure.py judge /tmp/m143
for r in 0 1 2; do python3 scripts/m143/measure.py time /tmp/m143 $r; done
for w in typed judge time; do python3 scripts/m143/summary.py $w scripts/m143/data; done   # from the records of this report
```

About 20 minutes on two cores. **Trusted:** Lean's kernel for each answer; the compiler and the scripts for the counts and times.
