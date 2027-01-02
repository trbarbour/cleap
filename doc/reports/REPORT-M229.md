# Report M229: the steps left for the sums, from the request alone

Brief: `doc/TASK-LEAN-AFTER-1702.md`, M229. Base: main ab819a02 (#1761). Proofs: `Cleap/Bridge/M229Steps.lean` and `M229Handover.lean`. Checked examples: `Cleap/Tests/M229Tests.lean`.

## Result

Step M222 proves that `#logic_neg_find` says no for `x = y`, `x + y = 2z + 1`, if the first half of its search leaves enough steps. That premise was checked by running the first half. **Now it is a theorem about the guards**:

> `Ready.handed`: if each unknown has a direction in which it grows for ever, and the divisions of the guards lead to a known list of rows, then the first half uses at most `total` steps. This holds for every limit, and however the first half ends.

For the example `total` is 173. The second half needs 1,776, so that 1,949 of the command's 2,000 steps are enough. `odd_no` has the reply and the check of its evidence, and **no run is assumed, of either half** (`Ready.accepted`).

The proofs use `propext` and `Quot.sound` only. No command, limit or trusted rule changes, and there is nothing to decide.

## 1. What is asked

`n` unknowns, `m` guards, `e` rows in the list, `l` unknowns that are never 0. `C(a, n)` is the number of choices of `n` out of `a`.

| premise (`Ready`) | what it says | the example |
| --- | --- | --- |
| `grows` | for each unknown a direction of numbers of 0 or more, in which it gains and no guard does | `(1, 1, 1)` for all three |
| `closed` | each division of a guard or a listed row is in the list, or a guard implies it | the list is `0 ≤ z`, half of `x + y ≤ 2z + 1` rounded down |
| `lifts` | some unknowns are above 0 wherever the guards hold. The list may be empty | `x` and `y` |

One round with `m` facts takes at most `C(n+m, n) - 1` steps to the first corner and `n · (C(n+m-l, n) - 1)` for the bounds (`round`). There are at most `e + 1` rounds, and the `i`-th has `i - 1` more facts.

| steps of the example | first round | second round | both |
| --- | --- | --- | --- |
| proved, `l` = 2 | 34 + 3 · 9 | 55 + 3 · 19 | 173 |
| proved, `l` = 0 | 34 + 3 · 34 | 55 + 3 · 55 | 356, more than the 224 that are allowed |
| evaluated | 2 | 2 | 4 |

**So the third premise was needed for the example.** An unknown that is never 0 is never a column of a corner (`no_column`), which leaves fewer choices of columns.

## 2. Two meanings of "no bound"

| | about the guards | about the search |
| --- | --- | --- |
| statement | no number is a limit for the unknown (`Grows.endless`) | `Tab.bound` doesn't end with a largest value (`never_bounded`) |
| needs | a direction **and** a feasible point | a direction, and the corner that the search starts from |
| without a feasible point | every number is a limit (`vacuous`), whatever directions there are | there is no corner, and no such search starts |
| without fuel | no difference | neither "bounded" nor "unbounded" but "spent" (`two_things`) |

`Ready` asks for no feasible point. The steps are counted also for guards that contradict each other, where the first half ends with that contradiction.

## 3. How it is shown

1. A largest value would be a multiple of the facts that no direction can pass. Step M222's `Aimed.most`, with the denominator 0, says so at once.
2. So no bound adds a fact, and only divisions can. A division rounds each coefficient down, so that a direction of a row is one of its division (`grows_divide`). The premise on the guards holds for all facts of all rounds.
3. A fact is added only if no other implies it. So none comes twice, each is in the list, and the number of rounds follows (`Held.count`).
4. A round that is not the last one has a new fact (`rounds_go`). A solution, a contradiction, a table that is too large, and spent fuel all end the search at once, and never cost more than the round itself.

## 4. Examples and controls

| example | | |
| --- | --- | --- |
| `odd`, `scaled` | as in step M222 | no, and the evidence is accepted for the guards as written |
| `clash` | `x = y`, `x ≥ y + 1` | both unknowns have a direction, and every number is a limit. At least 1,985 steps are left (`clash_handed`) |
| `capped` | `odd` with `z ≤ 5` | `z` has no direction at all, its limit is 5, and the search finds a bound for all three |
| `slope` | `x ≤ 3` | along `(0, 1)` no row grows, but that says nothing of `x`, which has the limit 3 |
| `less` | `x ≤ y` | no number is a limit for `x`. The stop test needs one step to say so, and with none it is "spent" |
| `too_little` | `odd` with 4 steps, and with 5 | 0 and 1 are left. The theorem holds there too, and says nothing below 174 |
| `row_missing`, `not_above` | `odd` with an empty list, or with `z` as an unknown that is never 0 | the premise fails |

## 5. What isn't shown

- **First unmet obligation: a request in which some unknown has a bound**, as in `capped`. Its bounds are new facts, and their number over the rounds isn't known from this theorem. Step M223 counts them for a fixed number of rounds, with far more steps.
- The 51 steps that remain for the example are few. One more listed row would already ask for too many. A count of both halves that doesn't begin each search anew would help more than further premises.
- Guards that are never an equality could be left out of the choices like the unknowns that are never 0. The example doesn't need it.
- The list, the directions and the unknowns that are never 0 are given by hand. `Ready` is checked, not searched for.

## 6. How to repeat it

`lake build Cleap.Bridge.M229Handover Cleap.Tests.M229Tests` takes about 10 seconds after its imports. The kernel checks every example, and the tests pin the axioms. To use the theorem for another request, copy `odd_grows`, `odd_above`, `odd_ready` and `odd_count` from the tests, and step M222's premises on the sums beside them.
