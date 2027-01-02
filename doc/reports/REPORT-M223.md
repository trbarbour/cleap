# Report M223: what any number of bounded rounds of the finder guarantees

Brief: `doc/TASK-LEAN-AFTER-1635.md`, M223. Base: main de8f2afa (#1702). Proofs: `Cleap/Bridge/M223Steps.lean`, `M223Facts.lean` and `M223Rounds.lean`. Checked examples: `Cleap/Tests/M223Tests.lean`.

## Result

Step M213 followed `#logic_neg_find`'s search into its second round. Now the theorem is about any number of rounds, by an invariant that each round keeps:

> `Levels.accepted`: take the largest value that fractions allow for each unknown, rounded down. Add these bounds to the guards, and do the same again, `l` times. If that ends in a contradiction in fractions, and the request has room for `l` levels (`Levels`), then the command's search says no, and
> the ordinary check accepts its evidence for the guards as they were written.

With the command's own limits this covers requests that need **three rounds**, such as `3x = 4y + 2`, `x + y ≤ 8`, `x + 1 ≤ 2y` (`third_no`). The first obstruction is the next round: for two or more unknowns the theorem's estimate of the numbers passes the 128 bits that a sum may have
(`no_third`). That is a limit of the estimate and not of the search, which does answer such a request in its fourth round (`fourth_run`).

Both premises are checked before the search. `Levels` is a finite check on the request and the limits. `Chain.check` has step M187's search decide each bound and the contradiction at the end, and `Chain.of_check` proves it sound.

The proofs use `propext` and `Quot.sound` only, and nothing from step M222. No command, limit or trusted rule changes, and there is nothing to decide.

## 1. The invariant

`Reached i k allow` says, of the state after `i` rounds with `k` cuts made and `allow` left:

| what | bound |
| --- | --- |
| each name has its row, and each line is right and no longer than a round's sums may be | |
| the numbers of a fact have a sum below `2 ^ sizeBy i` | `sizeBy 0 = b`, `sizeBy (i+1) = sizeBy i · (n+1) + n` |
| facts | `m + i·n + k` |
| divisors that the next round tries | `W + k · half H` |
| no coefficient is above `H` | `H` is the largest of the guards, and 1 at least |
| cuts made | `k ≤ cutsBy i`, and `k + allow` is no more than the command's allowance |

Here `n` is the number of unknowns, `m` the number of guards, and `W` counts the divisors of the guards (for each its largest coefficient less 1). `cutsBy 0 = 0`, and `cutsBy (i+1)` is the smaller of the allowance and `cutsBy i + W + cutsBy i · half H`, where `half H = (H+1)/2 - 1`.

`round_go` proves that a round keeps all of this, and gives each unknown with a bound its fact. Two facts about the new rows make the count possible without a run:

- **The fact of a bound has the coefficient 1 and no other** (`bound_light`), so it has no divisor to try.
- **A cut halves the coefficients**, rounded up (`cut_light`).

If a round adds nothing, the search ends there. Then the facts already have every level (`Chain.closed`), so the contradiction was there at the start of that round.

An unknown without a bound is left out of the level. The search for its bound ends, adds nothing, and its steps are counted.

## 2. The limits

| limit | enough is | parity, `l` = 1 | `third`, `l` = 2 | the command has |
| --- | --- | --- | --- | --- |
| rounds | `l + 1` | 2 | 3 | 8 |
| steps | `(n+1) · way` for each of the first `l` rounds, and `way` for the last | 69 | 818 | 2,000 |
| facts, before the last round | those so far, and `n` | 6 | 15 | 60 |
| size of a round's sums, in bits, before the last round | `2 · sizeBy i · (n+1) + 1` | 13 | 85 | 128 |
| size of the tables and of the last sum, in bits | the same, for all rounds | 49 | 265 | 1,024 |

`way = C(n + facts, n) - 1`, the choices of `n` columns among all names, less 1. `third_least` has the fourth column all at once, and one less in any of its entries isn't enough for `Levels`.

**The steps needed a better count.** Step M187 bounds the way to a corner by `2 ^ (n + facts)`. For `third` that is `2 ^ 31` in the third round. `Path.new` proves that the search never has the same columns twice on its way to a corner, so the choices of columns bound it. Parity needs 69 steps by this
count, and 346 by step M213's.

**How far this reaches** (computed from the formulas, for the command's limits). `b` is for guards whose numbers have a sum below `2 ^ b`. The guards are those with coefficients 1, 0 or -1, and `b` = 2.

| unknowns | two rounds: `b` up to | guards up to | three rounds: `b` up to | guards up to |
| --- | --- | --- | --- | --- |
| 1 | 31 | 59 | 15 | 58 |
| 2 | 21 | 29 | 6 | 20 |
| 3 | 15 | 10 | 3 | 6 |
| 4 | 12 | 5 | none | none |

A request outside this isn't one without an answer.

## 3. The examples of the brief

| example | | |
| --- | --- | --- |
| `parity`, two rounds | `x = y`, `x + y = 1` | no, by the theorem (`parity_no`) |
| `third`, three rounds | `3x = 4y + 2`, `x + y ≤ 8`, `x + 1 ≤ 2y` | no, by the theorem (`third_no`). First `x ≤ 4` and `y ≤ 3`, then `y ≤ 2`. No single level has a contradiction (`third_one`), and a run with two rounds has no answer in the first half, and with three it has (`third_rounds`) |
| `near`, a neighbour with a solution | `x + y ≤ 10` in its place | there is room, the reply is `x = 6`, `y = 4`, and no levels whatever contradict it (`near_yes`) |
| `loose`, an unbounded direction | parity and `x ≤ z` | `z` has no bound (`loose_free`), and the command says no, by the theorem (`loose_no`) |
| `third_loose` | `third` and `x ≤ z` | the theorem asks for 153 bits and 10,024 steps, more than the command has. With those limits it holds (`third_loose_no`). The run needs neither (`third_loose_run`) |
| `fourth`, four rounds | `2y = 3x + 6`, `4 ≤ 2x + y ≤ 9` | no, by the theorem, with 265 bits for the sums of a round and 2,873 steps (`fourth_no`). At the command's limits no `b` gives it room (`fourth_out`) |

The theorem doesn't say how many rounds a run takes. It may be fewer, since the cuts can find a contradiction earlier.

## 4. What isn't shown

- **First unmet obligation: a size that doesn't grow with each round.** `sizeBy` multiplies by `n + 1` each time, as if each bound were a new large number. The bounds of an unknown only fall from one round to the next, and a cut makes no number larger. So the size should grow only in rounds in which
  some unknown gets its first bound. That is an argument and not a proof. It would take the third level below 128 bits for two unknowns and small guards.
- **Then the steps.** Each round tries the divisors of the old facts again, and `cutsBy` counts those cuts as new. A cut that was made before is implied by a fact, so it adds none, unless it was refused. `fourth` needs 2,873 steps by the count here, above the command's 2,000.
- Bounds of sums, which the second half of the search has. This step is about the first half only.

## 5. How to repeat it

`lake build Cleap.Bridge.M223Rounds Cleap.Tests.M223Tests` takes a few seconds after its imports. The kernel checks every example, and the tests pin the axioms.
