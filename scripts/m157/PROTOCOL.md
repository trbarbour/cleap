# Step M157: amounts from the search's own derivations, fixed before the run

Brief: `doc/TASK-LEAN-AFTER-1201.md`, M157. Tree: main c0e7d49f, whose `#logic_neg_find` still has the limits 1,024, 128 and 256.

**The question.** Step M148 turns evidence for "no result" into an amount for one input. Its evidence was written by hand. How often is the derivation that the search itself finds good enough, with nothing changed in it?

**Known before this was written.** The two budget examples of step LU3 (Wednesday needs 10, a budget of 49) were looked at while the command was built. Both derivations give the budget's amounts of step M148, 7 and 1, with today's limits and with the new ones. The requests of the first list below were tried while the scripts were written, and four systems and four halves with another seed. That showed that the class `always` is needed.

## What is asked

`m157_ask` of `Amounts.lean` runs `NegFind.direct` with 1,024 bits for every sum: tables, rounds and the last sum. A "no" is checked by the kernel as in the command. Its derivation goes into `M157Reached.amount?` as it is, once for every public input:

1. `explain?` with this input left open gives a bound or a reason for none.
2. The same search runs at exactly that bound, with the other inputs as they are. A plan found there is passed on.
3. The kernel checks the statement `Amount.Means` for the answer. An answer that it refuses is a fault.

An input ends as `exactly` (smallest change, with a plan), `short` (lower bound; the search proves that this bound has no result), `open` (lower bound; the search doesn't decide), `never` (no number of this input is small enough), or withheld with step M148's reason.

## The requests

Free to look at:

- **desks x1, x4**: D1 to D4 and the base of step LU3. **weeks x1, x4, x60**: step LU1's 26 weeks at each scale.
- **places**: every closed request in `scripts/m33/Client.lean`, for any result or for one value.

**Held out**, asked once, after this file and the scripts are committed (seed 1571):

- **new desks**: 60 desks without a plan, each the base with one to three random numbers changed. **new weeks**: 60 weeks without a plan, made the same way.
- **systems**: 60 random queries with two or three unknowns, three to five guards, coefficients up to 5, and a public input as the constant of each guard. They are drawn until no point up to 40 satisfies them.
- **halves**: 60 more, drawn until also some fractions satisfy the guards. So a plain sum can't refute them, and the search has to divide.

## How the answers are judged

- **Suitable evidence**: at least one public input gets `exactly`, `short` or `open`, with the kernel's check. The rate is over the requests where the search says no and the kernel agrees. Those with an inequality that has no input at all, such as `1 ≤ 0`, are counted as `always` and left out of the rate: there is no result whatever the inputs are (`always_ok`), so there is no amount to give. Requests for one value aren't supported by step M148, and are counted apart, as are answers "yes", answers by the table, and errors.
- **Wanted**: at least 95% for the new desks and the new weeks. For the systems and the halves the rate is reported without a threshold.
- **No contradiction**: `run.py tables` counts plans without Lean. For each amount it looks for a result with a smaller change of the same input, and for each `exactly` it confirms a result at this change. For these two it only knows points up to 40, so there it can refute but not confirm. One contradiction is a failure of the step.
- No time is claimed. The milliseconds for all inputs of a request are recorded.

One JSON line for each request is kept in `runs.jsonl`, with the derivation. `run.py tables` reads it again.

## Expected

All rows of desks and weeks have the coefficients 1, 2 and 3, and their contradictions are plain sums, so nearly every "no" gives an amount. Many amounts for a person's hours in all will be `short`, as step M148 found for Ben. In the halves many amounts are withheld because of a division: the input that is divided can't stay open.

## Changes after the runs

- `run.py tables` needed too long for the weeks at scale 60. The count of plans for weeks now compares sums instead of trying every choice, and is itself compared with step LU1's on 86 weeks. The systems are searched without a loop for the last unknown. No request was asked again.
