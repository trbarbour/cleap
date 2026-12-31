# Report M213: what the second round of the finder guarantees

Brief: `doc/TASK-LEAN-AFTER-1570.md`, M213. Base: main d9903a84 (#1632). Proofs: `Cleap/Bridge/M213Replay.lean`, `M213Fact.lean` and `M213Second.lean`. Checked examples: `Cleap/Tests/M213Tests.lean`.

## Result

Step M196 showed what the first round of `#logic_neg_find`'s search finds: every contradiction in fractions. Parity, `x = y` and `x + y = 1`, isn't one, since two halves satisfy it. The search finds it a round later, and until now only a run showed that. **Now it is a theorem, and parity is one instance**:

> `Two.accepted`: take the largest value that fractions allow for each unknown, rounded down. If the guards with these bounds have no solution in fractions, and the request has room (`Two`), then the command's search says no, and the ordinary check accepts its evidence for the guards as
> they were written.

For parity the bounds are `x ≤ 1/2` and `y ≤ 1/2`, so 0 and 0, and `0 + 0 = 1` is a contradiction (`parity_rounded`). `parity_no` has the reply and the check without a run of the search.

Both premises can be checked before the search. `Two` is a finite check on the request and the limits. Each bound, and the contradiction itself, is a contradiction in fractions (`under_iff`), which step M187's search decides.

The proofs use `propext` and `Quot.sound` only. No command, limit or trusted rule changes, and there is nothing to decide.

## 1. The limits, each on its own

`n` unknowns, `m` guards, the numbers of each guard with a sum below `2 ^ b`, and `c` the smaller of the allowance for divisors and the number of divisors there are
(for each guard its largest coefficient less 1, all added).

| limit | enough is (`Two`) | parity, with `n` = 2, `m` = 4, `b` = 2, `c` = 0 | parity's first half needs | the command has |
| --- | --- | --- | --- | --- |
| rounds | 2 | 2 | 2 | 8 |
| steps | `(2^(n+m) - 1) + n · (C(n+m, n) - 1) + (2^(2n+m+c) - 1)` | 346 | 7 | 2,000 |
| facts | `m + n` | 6 | 5 | 60 |
| size of a round's sums, in bits | `2b(n+1) + 1` | 13 | 2 | 128 |
| size of the tables, in bits | `2(b(n+1) + n)(n+1) + 1` | 49 | 5 | 1,024 |
| size of the last sum, in bits | the same | 49 | 2 | 1,024 |
| divisions of facts | none | 0 | 0 | 1,000 |

`parity_least` has the third column all at once. The fourth column is what a run needs with the other limits at the command's values, and one less is not enough (`limit_rounds` to `limit_last`).

**No division of a fact is asked for.** The bound's row is divided when it is added, and that isn't charged to the allowance. The divisions after the bounds (cuts) can only cost: each may be one more fact in the second round, which doubles the number of steps that is enough. That is why `c` is
in the row for the steps.

**The steps are the narrow limit.** With the command's 2,000 steps and guards whose coefficients are 1, 0 or -1, the theorem covers up to 8 guards with one unknown, 6 with two, 4 with three and 2 with four. The numbers `2^k` count choices of columns, and the search takes far fewer steps
(7 where 346 are enough). So a request outside `Two` isn't one without an answer.

## 2. How it is shown

1. **The bound is found.** From a corner of a round (step M204's `Stand`), the search for the largest value of an unknown ends within its steps, and no step is refused for its size (`bound_free`). It can't end with "no bound", since the direction found there would lead to larger and larger
   values (`Stand.no_ray`). At its end the value is below `B + 1` (`Stand.bounded`).
2. **It is divided.** The table's equation, as a sum of guards, says `g · j ≤ k` and nothing about other unknowns. The coefficient `g` divides the row, and the result implies `j ≤ B` (`new_fact`). It becomes a fact, unless a fact that is there says as much.
3. **It lasts.** Later bounds and the cuts lose no fact, change no name, and bring no number longer than the tables of the first round had (`bounds_go`, `cuts_go`, `next_small`).
4. **The next round ends.** Its facts have no solution in fractions, so step M187's bound on the steps applies (`last_round`). If the first round added nothing, it would have had the contradiction itself.
5. **The evidence passes.** The search turns the contradiction into a derivation, leaves out lines that nothing needs, and replays it with a limit on the width of each sum. *No theorem said that this replay can't be the one that stops.* It can't: each sum was estimated before it was made, and new
   numbers for the lines don't change the estimate (`narrow_check`, `closes_lines`). This holds for any number of rounds.
6. Step M205 takes it to the guards as written.

## 3. The examples of the brief

| example | | |
| --- | --- | --- |
| `parity` | `x = y`, `x + y = 1` | no, by the theorem. Lines: `2x ≤ 1`, divided `x ≤ 0`, and the last sum (`parity_lines`) |
| `even`, a neighbour with a solution | `x = y`, `x + y = 2` | there is room, and the reply is `x = y = 1`. No bounds contradict it (`even_free`) |
| `guards`, the division of the written guards alone | `2x ≤ 1`, `1 ≤ 2x` | the first round has it, by step M196's theorem, with a limit of one round (`guards_no`) |
| `scaled`, both divisions | `3x = 3y`, `2x + 2y = 2` | divided it is parity, so the theorem has it too (`scaled_no`) |

## 4. What isn't shown

- **First unmet obligation: a bound for a sum of unknowns.** In `x = y`, `x + y = 2z + 1` no unknown has a bound, so there is nothing to round down (`odd_free`). The first half of the search ends there without an answer, and the second half has one from the bounds of sums (`odd_later`). Its state
  also drops facts, so steps 3 and 5 above need their own versions there. Step M204 has already shown that these searches end (`Stand.sum_ends`).
- A third round. Steps 1 to 5 can be repeated from the second round's state. What is missing is only the invariant that says so for `k` rounds, and `Two` would grow by the same factors for each.
- A smaller number of steps. The bounds of the unknowns already have the binomial number of step M204, and the way to a corner still has step M187's power of 2.

## 5. How to repeat it

`lake build Cleap.Bridge.M213Second Cleap.Tests.M213Tests` takes a few seconds after its imports. The kernel checks every example, and the tests pin the axioms.
