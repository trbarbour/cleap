# Report M240: the steps of the first half, where only some unknowns have a limit

Brief: `doc/TASK-LEAN-AFTER-1763.md`, M240 (PR 1816). Base: main f6540aed3. Proofs: `Cleap/Bridge/M240Mixed.lean`. Checked examples: `Cleap/Tests/M240Tests.lean`.

## Result

`#logic_neg_find` searches in two halves, and the second one gets the steps that the first one leaves. Step M229 counts the first half's steps from the request alone, but only if every unknown grows for ever. **Now each unknown may grow or have a largest value** (`Mixed.handed`).

**`2x + z ≤ 2y + 2`, `2y + z ≤ 2x`, `1 ≤ z` is proved at the command's own limits, with no run assumed of either half** (`mixed_no`). `x` and `y` grow together, and `z` is at most 1.

| | steps |
| --- | ---: |
| first half, by this step | 386 |
| second half, by step M231 | 1,040 |
| together | 1,426 |
| the command has | 2,000 |

The first half doesn't answer this request itself (`mixed_run`), so the second one is needed. A run of the first half uses 6 steps. That run is a check of the estimate, and no premise.

**`capped` isn't reached**: `x = y`, `x + y = 2z + 1`, `z ≤ 5`. The theorem holds for it, but it allows 44,452 steps (section 4).

The proofs use `propext` and `Quot.sound` only. No command, limit or trusted rule changes, and there is nothing to decide.

## 1. What is asked

`Mixed n gs lifted extra` speaks of the guards and of one list, `extra`: all rows that a round may add.

- **An unknown that grows** has a direction in which no guard and no listed row grows.
- **An unknown with a limit** has two whole numbers, `lo` and `hi`. The guards have the limit `hi` in fractions, rounded down. `lo` is 0, or a point that satisfies the guards and all listed rows has at least `lo` for this unknown. Each row `j ≤ q` with `q` from `lo` to `hi` is listed, or a guard has it.
- **Divisions**: each one of a guard or of a listed row is listed, or a guard has it.
- `lifted` has unknowns that are never 0, as in step M229. Each makes the count smaller.

If the guards have a solution in fractions, each unknown is of one of the two kinds, by step M230's `ray_or_under`.

## 2. How it is shown

1. **The fact of a bound is known but for one number.** It is exactly `j ≤ q`, and `q` is at most any limit that the facts had already (step M230). New here is the other side: `q` is the largest value rounded down and not less (`bound_floor`). So a point of the facts keeps `q` at `lo` or above (`floor_point`).
2. **The point stays.** All facts are guards or listed rows, and it satisfies both. So it is asked for once, and not in each round.
3. **No fact comes twice** (`Held`). A row that a fact implies isn't added. So a cut that is made again in a later round costs no fact, and each round but the last one has at least one new listed row.
4. **The count.** `round n l m` is step M229's number of steps for a round with `m` facts. With `k` rounds allowed, `most` adds the `k` longest rounds that are possible. It is never more than step M229's `total` (`most_total`).
5. **The limits.** The theorem is for all limits. If a sum or a table is too long, or the facts or divisors run out, a fact is missing or the half ends, and the count still holds. In `none_added` no sum is allowed, so that no row is ever added, and the count holds (`narrow`).

## 3. Examples and controls

| example | what it shows | |
| --- | --- | --- |
| `odd`, step M229's request | all unknowns grow, and the count is the same 173 | `odd_count`, `odd_handed` |
| `rounded`: `2x + z ≤ 2y + 2`, `3y + z ≤ 3x`, `1 ≤ z` | `z` is at most 6/5, so that the bound is rounded. The first half takes at most 1,083 steps, and with the second half's 1,040 these are 123 too many | `rounded_count` |
| one round allowed | 185 steps instead of 386 | `few_rounds`, `one_round` |
| `z ≤ 1` isn't listed | the premise fails, for each `lo` | `cap_missing` |
| no point is given | then `z ≤ 0` would have to be listed too | `low_missing` |
| `capped` with the point (11/2, 11/2, 5) | the point satisfies the guards, but not `x ≤ 5`. The run goes on to `x ≤ 4` | `point_lost` |
| `z` in `mixed` | it has no direction, so that step M229 has nothing to say | `no_direction` |

`mixed` and `rounded` were found with a small search outside Lean over requests with three guards that only see `x - y` and `z`. With two unknowns, one that grows and one with a limit, the second half seems to have no work, since a bound and the divisions of the guards settle it. This is an argument on paper, not a theorem.

## 4. What isn't shown

**The first thing that is missing: a count for bounds that fall step by step.** In `capped` no point with whole numbers is left, so `x`, `y` and `z` may have each bound down to 0. These are 17 rows, 23 facts in all, and the count takes the eight longest rounds. The run ends its eight rounds after 36 steps. The estimate loses in two places:

- It lets the facts come in the worst order, as if the last rounds had all of them.
- In each round each search may visit every choice of columns (`near`). This is the same slack as in step M230's `fifth`.

With `slant` (step M231) both unknowns have a limit, and it is the same: 2,172 steps for the first half alone (`slant_count`), where a run uses 20. So step M231's theorem on `slant` still needs its run.

Nothing is said of how often real requests are of this kind.

## 5. How to repeat it

`lake build Cleap.Bridge.M240Mixed Cleap.Tests.M240Tests` takes about 15 seconds after its imports. The kernel checks every example, and the tests pin the axioms.
