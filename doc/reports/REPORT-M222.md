# Report M222: what the bounds of sums guarantee

Brief: `doc/TASK-LEAN-AFTER-1635.md`, M222. Base: main b89a8f2a (#1700). Proofs: `Cleap/Bridge/M222Steps.lean`, `M222Sum.lean` and `M222Later.lean`. Checked examples: `Cleap/Tests/M222Tests.lean`.

## Result

In `x = y`, `x + y = 2z + 1` no unknown has a bound, so step M213's theorem has nothing to round down. `#logic_neg_find` says no there in the second half of its search, which also bounds the sums and differences of two unknowns. Until now only a run showed that. **Now it is a theorem**:

> `Pairs.accepted`: take the largest value that fractions allow for any of the unknowns and of their sums and differences of two, rounded down. If the guards with these limits have no solution in fractions, the request has room (`Pairs`), and the first half of the search leaves enough steps, then the
> command's search says no, and the ordinary check accepts its evidence for the guards as they were written.

For the example the limits are `x - z ≤ 1/2` and `z - x ≤ -1/2`, so 0 and -1, and these contradict each other (`odd_limited`). `odd_no` has the reply and the check, with the command's own limits, without a run of the second half.

**One premise remains that isn't read off the request**: the number of steps that the first half leaves (`handed`). It is stated before the second half runs, and it says nothing about what either half finds. For the example the second half needs 1,776 steps and gets 1,996 (`odd_steps`).
All other premises are checks of the request and the limits.

The proofs use `propext` and `Quot.sound` only. No command, limit or trusted rule changes, and there is nothing to decide.

## 1. What is asked

`n` unknowns, `m` guards with a sum of the numbers below `2 ^ b`, `k` sums that can give a new fact, and `c` divisors (for each guard its largest coefficient less 1, all added). `C(a, n)` is the number of choices of `n` out of `a`. There are `n + 2n(n-1)` directions, the finder's sums.

| limit | enough is | the example, with `n` = 3, `m` = 4, `b` = 3, `k` = 9, `c` = 2 | a run needs | the command has |
| --- | --- | --- | --- | --- |
| steps of the second half (`stepsFor`) | `(n + 1)(C(n+m, n) - 1) + directions · (C(n+m+1, n) - 1) + (C(n+m+k+c, n) - 1)` | 1,776 | 15 | what the first half leaves of 2,000 |
| facts | `m + k` | 13 | 5 | 60 |
| lines of proofs | `2k` | 18 | 6 | 1,000 |
| size of a round's sums, in bits | `2b(n+1) + 1` | 25 | 2 | 128 |
| size of the tables and of the last sum, in bits | `2(b(n+1) + n)(n+1) + 1` | 121 | 5 and 2 | 1,024 |
| rounds | 2 | 2 | 2 | 8 |
| eviction | off | off | off | off |

`odd_least` and `odd_least_no` have the third column all at once, with 1,780 steps for both halves, of which the first one uses 4. The fourth column is evaluated. The places, lines and steps in it are checked in the tests, the sizes and rounds were read off runs once.

**A smaller bound on the steps was needed.** Step M187 allows `2 ^ (n+m)` steps to the first corner. `M222Steps` has `C(n+m, n)` for the same search, by the same induction: a name that moves for the last time is a column on one side of that step and not on the other, which is Pascal's rule.
In the last round that is 815 steps instead of 262,143.

**So are the spared sums.** A sum costs a place only if it can give a new fact. It can't if it grows for ever, or if it reaches the limit that a guard sets for it already. One point, or one direction, shows either (`sparedBy`). In the example 9 of the 18 unknowns and sums are spared. Without this, the theorem would ask for more steps than the command has.

**The reach at 2,000 steps** is by arithmetic from `stepsFor`, before what the first half uses: with two unknowns up to 13 guards and more, with three up to 5 guards if enough sums are spared (17 facts and divisors with two guards, 12 with four, 7 with five), with four unknowns only 2 guards.
The search itself takes far fewer steps, so a request outside this isn't one without an answer.

## 2. How it is shown

1. **The sum's equation.** The finder adds an equation for the sum to the round's table. At all numbers that satisfy the table, it says what the sum is (`objective_at`). Each unknown has to be in the table, and no step loses one (`There.pivot`).
2. **The new fact is exact.** At the end of the search for the largest value, the new row is the sum itself with that value rounded down, whatever common factor the table had (`Aimed.exact`). Where a limit holds the search can't say "no limit" (`Aimed.unbounded`).
3. **Dropped facts.** The second half drops each fact that a new one implies. The invariant `Stage` doesn't say that facts stay. It says that each fact of the round's beginning is there or another one implies it (`covers`), and this passes from step to step. With eviction off nothing else goes.
   A fact keeps its name and proof in the archive when it goes, so the later divisions of it are still right (`Stage.cut`).
4. **Places.** Each sum that isn't spared takes one place and two lines at most. The divisions come last. They can find no place, and then they change nothing.
5. **The next round** ends with the contradiction (`last_round`). If no fact had come, the round before would have had it.
6. **Widths and replay.** No number of a new fact is longer than the tables of its round. Each sum was estimated before it was made, so step M213's `closes_lines` has the replay, and step M205 takes the evidence to the guards as written.

If the first half has an answer itself, it is a no as well, since no whole numbers satisfy the guards (`Limited.none`).

## 3. Examples and controls

| example | | |
| --- | --- | --- |
| `odd` | `x = y`, `x + y = 2z + 1` | no, by the theorem |
| `scaled` | `3x = 3y`, `2x + 2y = 4z + 2` | no, and the evidence is for these guards (`scaled_no`) |
| `even`, the neighbour | `x = y`, `x + y = 2z` | there is room, and the reply is a solution. No limits of sums contradict it, whichever are chosen (`even_free`) |
| too few steps | `odd` with 18 | the search stops, and with 19 it says no (`too_few`). Here `handed` is 14, and only the premise on the steps fails |
| a lost fact: no place | `odd` with 4 facts | every new fact is left out and the search stops, with 5 it says no (`no_place`) |
| a lost fact: pushed out | `odd` with 5 facts and eviction on | the search stops, with 6 it says no (`pushed_out`). So the premise that eviction is off can't just be left out |
| nothing dropped | `odd` without dropping | 8 facts are needed and not 5 (`dropped`) |

The controls on places and lines are about one search (`once`). The command has a second search with limits of its own, which would hide them.

## 4. What isn't shown

- **First unmet obligation: a number of steps for the first half, from the request alone.** `handed` is a run of that half. A theorem would follow its rounds, whose facts only grow, and the numbers for eight rounds are far above 2,000. What would serve is a theorem that the first half ends early where no unknown has a bound.
- Sums of three unknowns or with larger coefficients. The finder doesn't bound them.
- A third round of sums. `Stage` is an invariant of one round.
- Requests with four unknowns and more than 2 guards, for the command's steps. The product of sums and steps is the largest part of the number, and it takes each sum's search as if it began anew.

## 5. How to repeat it

`lake build Cleap.Bridge.M222Later Cleap.Tests.M222Tests` takes about 20 seconds after its imports. The kernel checks every example, and the tests pin the axioms. To use the theorem for another request, copy `odd_limited`, `odd_room` and `odd_steps` from the tests: the limits of the sums, a point for each spared sum, and the steps.
