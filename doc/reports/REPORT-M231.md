# Report M231: a second round with the bounds of pairs

Brief: `doc/TASK-LEAN-AFTER-1702.md`, M231. Base: main ab819a02 (#1761). Proofs: `Cleap/Bridge/M231Divisors.lean` and `M231Rounds.lean`. Checked examples: `Cleap/Tests/M231Tests.lean`. Nothing here uses steps M229 or M230.

## Result

Step M222 follows the second half of `#logic_neg_find`'s search for one round with the limits of the unknowns and of their sums and differences of two. **Now a second round is a theorem as well**:

> `Twice.accepted`: take the largest values of these sums, rounded down, add them to the guards, and do the same again. If the result has no solution in fractions, the request has room (`Twice`), and the first half of the search leaves enough steps (`stepsOf`), then the command's search says no,
> and the ordinary check accepts its evidence for the guards as they were written.

**`3x + 3 = 5y`, `x ≤ 3` needs it, and it fits the command's limits**: 1,731 steps are enough, and 1,980 are left (`slant_steps`, `slant_no`).

* One level of limits is never enough there, whichever are chosen (`slant_once`).
* Nor are two levels of limits of the unknowns alone (`slant_unknowns`), and step M223 has no room for three.
* The search itself stops with two rounds and says no with three (`later_round`).

The proofs use `propext` and `Quot.sound` only. No command, limit or trusted rule changes, and there is nothing to decide.

## 1. The example

| | limits | rounded down |
| --- | --- | --- |
| first level | `3/5 ≤ y ≤ 12/5`, `-3/5 ≤ x - y ≤ 3/5` | `1 ≤ y ≤ 2`, `x = y` |
| left in fractions | `x = y = 3/2` | |
| second level | `3/2 ≤ x ≤ 3/2` | `x ≤ 1` and `2 ≤ x` |

**A bound below 0**: the largest value of `-y` is -3/5, and it is rounded down to -1, not to 0.

## 2. What is asked

`n` unknowns, `m` guards, `D = n + |directions|` sums, `k` of them not spared, `c` divisions of guards that give something new, `g` divisors of the facts. `C(a, n)` is the number of choices of `n` out of `a`, and a round with `m` facts takes at most
`one(m) = (n+1)(C(n+m, n) - 1) + |directions|(C(n+m+1, n) - 1)` steps.

| | enough is | `slant`, with `n` = 2, `m` = 3, `k` = 7, `c` = 3 | the command has |
| --- | --- | --- | --- |
| facts in the second round | `m₁ = m + k + c` | 13 | 60, with `D` more |
| facts in the last round | `m₂ = m₁ + D + g₁` | 33 | no limit is asked here |
| steps | `one(m) + one(m₁) + C(n+m₂, n) - 1` | 111 + 1,026 + 594 = 1,731 | what the first half leaves of 2,000 |
| size of the second round's sums, in bits | `2b₁(n+1) + 1`, `b₁ = b(n+1) + n` | 85, with `b` = 4 | 128 |
| size of the last round, in bits | `2b₂(n+1) + 1`, `b₂ = b₁(n+1) + n` | 265 | 1,024 |
| rounds | 3 | 3 | 8 |

`Twice` is decided by `decide`, and all its numbers come from the request and the chosen limits. **The steps that the first half leaves are still a run of that half** (`handed`), as in step M222. Step M229 has a theorem for requests where no unknown has a bound, which isn't so here.

**The divisions had to be counted better.** Step M222 allows one new fact for each divisor of a guard. Here a division counts only if no guard and no limit of the first level implies its row (`idleBy`). In `slant` 3 of 8 count. In step M222's own request none of 2 does, so that its number of steps falls from 1,776 to 1,520 (`odd_steps`).

## 3. How it is shown

1. `round_go` takes a round from any state, not only from the guards: with its own lines, facts and number of new facts so far. It reuses step M222's `bounds_go`, `sums_go` and `Stage.cut` as they are.
2. **Dropped facts.** Each old row is implied by a fact that is there (`Covers`), and so is each limit. This passes through both rounds. In `slant` the guard `x ≤ 3` itself is dropped for `x ≤ 1` (`guard_gone`).
3. If a round adds nothing, its facts have all their own limits. Then they have every level, and the round would have ended at its start (`Levels.closed`).
4. **The divisors of the second round.** The fact of a sum has the coefficients 1, -1 and 0, so none to try (`exact_light`). A division halves the coefficients, as in step M223. Dropping a fact only takes divisors away (`Light.add`).
5. The evidence names lines of the archive, where dropped facts stay. Steps M213 and M205 take it to the guards as written.

The induction is for any number of levels. Only the limits stop it (section 5).

## 4. Examples and controls

| example | | |
| --- | --- | --- |
| `slant` | `3x + 3 = 5y`, `x ≤ 3` | no, by two levels |
| `wider`, the neighbour | `x ≤ 4` instead | there is room, and the reply is `(4, 3)`. No levels contradict it, however many (`wider_free`) |
| `odd` | `x = y`, `x + y = 2z + 1` | no, by one level, which the theorem has as well (`odd_no`) |
| too few rounds | `slant` with 2 | the search stops, with 3 it says no. The second half alone does the same (`later_second`) |
| too few places | `slant` with 3 facts | the search stops, with 4 it says no |
| pushed out | with eviction on | 10 facts are needed, 9 aren't enough |
| nothing dropped | without dropping | 12 facts are needed, 11 aren't enough (`places`) |
| too few steps | `slant` with 19 | the search stops, with 20 it says no |

The controls on places and steps are about one search (`once`), since the command's second one has limits of its own.

**In the actual run the first half finds the answer to `slant` already**, with its own later rounds and its divisions. The theorem doesn't need that, and no theorem so far says it. For three unknowns, as in `odd`, two levels ask for too many steps at the moment.

## 5. What isn't shown

- **First unmet obligation: two levels for three unknowns within 2,000 steps.** For `odd` they would ask for 20,521 (`odd_twice`), and the other limits have the room. The largest part is the 15 sums of the second round, each counted as if its search began anew, and no sum is spared there.
- A third level: with two or more unknowns its sums may need 157 bits by this count, and a round may have 128 (`no_third`).
- The steps of the first half for `slant`, as said above.
- How common such requests are. In a search over two unknowns (an equation with coefficients up to 5 and one more guard, constants up to 10) 2,502 of 1.4 million requests needed two levels, and 81,140 needed one. With coefficients up to 4 none needed two. This is evaluated outside Lean and not proved.

## 6. How to repeat it

`lake build Cleap.Bridge.M231Rounds Cleap.Tests.M231Tests` takes about 30 seconds after its imports. The kernel checks every example, and the tests pin the axioms. To use the theorem for another request, copy `first`, `next`, `slant_levels`, `slant_spared`, `slant_room` and `slant_steps` from the tests.
