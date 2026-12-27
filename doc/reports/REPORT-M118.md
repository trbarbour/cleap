# Report: step M118 (why dividing a guard loses a point)

27 December 2026 · brief: `doc/TASK-LEAN-AFTER-976.md`, M118 (PR 1017) · base: d4b040b4, Lean 4.36.0 · definitions and proofs: `Cleap/Bridge/M118Lost.lean` · tests: `M118Tests.lean` · count: `scripts/m118` · trace: `doc/trace/M118.md`

**Dividing a guard by the common divisor of its coefficients keeps every solution, but not the point that the finder reaches. That is now proved for an endless family: for `2a + 2b ≥ 2n - 1` and `b ≥ s · a` the finder has a point from the guards as they are, for all `s, n ≥ 1`. From the divided guards it has none if `s + 1` doesn't divide `n`, whatever its limits are.** Step M56's kind of example, `2a + 2b ≥ 9` with `b ≥ 3a`, is `s = 3, n = 5`.

- **More limits don't help.** The search on the divided guards ends after one round, because nothing new follows from them. A second search on the guards as they are does help.
- **In the family, a name decides.** The divided guards in the other order have a point again, for all `s` and `n`.
- **Nothing is lost if no guard has a constant above 0**, for any coefficients and any number of unknowns. That is proved as well.
- **A lost point is a stop, never a wrong answer.** No exclusion stood against a point in 30,979 random requests.

No rule, table, solver or default is changed here, and no new order of divisors is proposed.

## 1. Solutions and candidate are two things

| What | Kept by dividing? | Theorem |
| --- | --- | --- |
| The solutions in natural numbers | always | `same_solutions` here, `M56Scale.scaled_sol` in general |
| The finder's point, for the family with `s + 1` not dividing `n` | **never** | `lost`, `lost_scaled` (step M56's own finder) |
| Why the search ends there | nothing new follows, from one round and two steps on | `lost_closed` |
| The finder's point, for the family with `s + 1` dividing `n` | yes, the same point | `kept` |
| The finder's point where no constant is above 0 | yes, it is 0 | `origin_kept` |
| The finder's point where no guard has a common divisor | yes, the request is unchanged | `primitive_kept` |

`lost` needs two rounds, six steps, three facts and one divisor for the guards as they are. With one less of any of these the example has no point (`limits_needed`). So the family lies far inside the usual limits.

## 2. How the point is lost

Both searches come to the corner `a = n / (s + 1)`, `b = s · n / (s + 1)`, which isn't whole. Then the finder looks for the largest `b`. Two columns of the table allow it to grow: the slack of `a + b ≥ n`, and the slack of `b ≥ s · a`. Both show that `b` has no largest value.

- Through the first one this takes no step. The corner stays, and no other point is tried.
- Through the second one it takes one step, to the corner `(0, n)`, which is whole.

The finder takes the column whose name comes first (Bland's rule, which keeps the method from running in a circle). In the divided request `a + b ≥ n` is guard 0 and comes first. In the original one guard 0 is `2a + 2b ≥ 2n - 1`. The rounded row `a + b ≥ n` is a derived line there, and lines come after all guards. So the finder takes the second column and has its point.

**The rounding is needed.** With `2a + 2b ≥ 10` the line `a + b ≥ 5` is made as well, but the corner of guard 0 already satisfies it. So guard 0 keeps its column, comes first, and both searches stop (`exact_first`).

The proofs follow the tables step by step with `s` and `n` as variables. The cuts of `b ≥ s · a` are followed too: for each divisor they give a row that the guard itself implies (`keep_slope`).

## 3. Controls

| Request | From the guards as they are | From the divided ones | Test |
| --- | --- | --- | --- |
| `2a + 2b ≥ 9`, `b ≥ 3a` | (0, 5) | stops | `example_lost` |
| Slope 10¹², `n` = 10¹² - 1 | (0, n), with one divisor | none, for all limits | `large_lost` |
| First sign reversed: `2a + 2b ≤ 9` | (0, 0) | (0, 0) | `reversed_first` |
| Second sign reversed: `b ≤ 3a` | (5, 0) | (5, 0) | `reversed_second` |
| Both signs of the first: `2a + 2b = 9` | excluded | excluded | `both_signs` |
| Primitive: `a + b ≥ 5`, `b ≥ 3a` | stops | the same request | `primitive_first` |
| Exact constant: `2a + 2b ≥ 10`, `b ≥ 3a` | stops | stops | `exact_first` |
| **Exact constant, lost all the same**: `a ≥ 2b + 4c`, `12c ≥ 9b + 6` | (12, 2, 2) | stops | `exact_lost` |
| Two requests where dividing finds the point | stops | a point | `gained_exact`, `gained_rounded` |

`request` has the example as a term of the source language. The point is evidence that the term has a result. The search on the divided guards has none, and doesn't say that there is no result.

## 4. How general the two reasons are

`scripts/m118/PROTOCOL.md` was fixed before this run, on seeds that hadn't been used. Random systems with 2 or 3 unknowns and 2 to 4 guards. In `exact` each common divisor divides its constant.

| | Requests | Same point | Another point | Lost | Gained |
| --- | ---: | ---: | ---: | ---: | ---: |
| `exact`, 1 round | 10,979 | 5,203 | 0 | 0 | 0 |
| `exact`, 8 rounds | 10,979 | 6,648 | 89 | 135 | 6 |
| `any`, 1 round | 20,000 | 4,366 | 140 | 2 | 4,443 |
| `any`, 8 rounds | 20,000 | 10,212 | 912 | 119 | 160 |

- **With exact constants the first round is the same.** Not one of 5,203 points differed. The reason, not yet a proof: each choice of the method looks at a sign, or compares fractions that a positive factor of a row doesn't change.
- **So with exact constants a loss comes from the cuts**, which later rounds use. Undivided guards have more of them.
- **My third expectation was wrong.** Putting the divided guards last brought back 1 of 135 lost points and 6 of 119, and lost others. In total it is worse than leaving the order alone (174 and 173 lost). The order explains the family, and it's no remedy for requests in general.

## 5. Open

- **The first unmet obligation** is a proof for `exact` in one round. It needs a relation between two tables that differ by positive factors of their rows, kept by each pivot. That uses the exact divisions inside a pivot, which step M95 has for one table.
- **For the finder**: a search on the original guards after a stop on the divided ones is the only remedy that this step supports. What it costs is the question of step M124.

## Commands

```
lake build Cleap.Bridge.M118Tests
lake env lean scripts/m118/Count.lean
```
