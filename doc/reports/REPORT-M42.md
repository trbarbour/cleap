# Report: step M42 (rows that say nothing new are left out)

25 December 2026 · brief: `doc/TASK-LEAN-AFTER-625.md`, M42 (PR 654) · base: main c353322, Lean 4.36.0 · experiment: `Cleap/Bridge/M42Thin.lean` · tests: `M42Tests.lean` · measurement: `scripts/m42` · trace: `doc/trace/M42.md`

**Rows that say nothing new can be left out before the first elimination and after each, and nothing else changes: the visible values are the same, and so are the hidden numbers that complete them.** On the 45 difficult requests this helps little. No refusal goes away and the largest lists stay the same. On larger generated systems the most rows made at once falls from 195 to 29.

- **No order is lost** (`run_of_run`). Where step M35 comes to the end, this does too, with at most as many rows at each link.
- **Some orders are gained**, which I hadn't expected. A row that always holds can have the coefficient that stops step M35. In the sparse systems 11,203 more orders come to the end, beside 39,777.
- **The 41 requests of the 45 that step M35 refuses stay refused.** Stronger ways to leave out rows reach 11 of them, by dividing rows and by combining several.

No rule of the library, table, finder or default is changed.

## 1. What is proved

A `Rule` says when a row may go: by itself, or beside one other row. It carries the proof of both cases, so a rule that keeps the weaker of two bounds can't be written down (`reversed_rule`).

`simple` has the three cases of the brief:

| Case | A row goes if |
| --- | --- |
| Duplicate | the same row is there |
| Weaker bound | another row has the same coefficients and a constant that is at least as large |
| Natural numbers | no coefficient is above 0, and neither is the constant |

| Theorem | Says |
| --- | --- |
| `clean_iff` | the same natural numbers satisfy the rows before and after, for every rule |
| `clean_sublist` | the rows that are left are as they were, in their order |
| `mem_simple` | **exactly which rows are left**: those that can fail and have the largest constant for their coefficients |
| `simple_lefts` | each left side is there at most once |
| `contradiction_stays` | a row such as `1 ≤ 0` stays, itself or with a larger constant |
| `run_iff`, `run_lift` | the last rows are exact for the **original** rows, and visible numbers are completed to a solution of those |
| `run_same`, `run_perm` | the same visible relation as step M35's, and for any two orders and rules |
| `run_lift_same` | for the same order, **the same completion as step M35's**, number by number |
| `run_of_run` | where step M35 ends, this ends with the same limit, and has never made more rows after a link |
| `derives_iff_visible` | the values of a term, as in step M35 |

**Why the completion is the same:** each hidden number is the least that works, and rows with the same solutions have the same least number.

**Choices.** The rules act between the links and leave step M29's elimination as it is. The limit is for the rows as they are made, since they are all there for a moment. The driver takes the rule as a parameter, so each case can be measured by itself, and a stronger rule needs no new proof about chains.

## 2. Examples and controls

| Example | Result | In `M42Tests` |
| --- | --- | --- |
| `x + y ≤ 3` and `x + y ≤ 4` | the first stays, in both orders. Without it 4 would be let in | `cases_`, `one_unit` |
| `x ≤ y` and `y ≤ x`; `x + y ≤ 3` and `3 ≤ x + y` | all stay | `reversed` |
| `0 ≤ x`, `1 ≤ x`, `x ≤ 0` | only the first goes | `natural_edge` |
| `0 ≤ 0`, `1 ≤ 0`, `2 ≤ 0` | the first goes; of the other two the last stays | `constants` |
| Step M35's first example | one row at the end instead of six, and the same values, all from 2 on | `atLeastTwo_out`, `atLeastTwo_values` |
| `0 ≤ 2 s` among the guards | step M35 is refused, and here the chain ends | `idle_stops` |
| `2 s ≤ a`, made by an elimination | refused as before | `made_stays` |
| Six rows around `t`, limit 11 | refused as before, since 12 are made. With a limit of 12 five are left | `limited` |
| A system without a solution, all unknowns out | the row `1 ≤ 0`, and nothing else | `empty_out` |

In a refusal the row's number counts the rows that are there at that moment, so it can differ from step M35's.

## 3. The 45 requests

`scripts/m42/run.sh` takes out all unknowns but the first, in every order, with a limit of 200 rows, on step M35's requests. The 45 requests are 32 different systems, as some come with two requested values.

| | Step M35 | Simple rules |
| --- | --- | --- |
| Requests where every, some or no order ends | 1, 3, 41 | 1, 3, 41 |
| Orders that end, of 270 | 17 | 17 |
| Refusals, all for a coefficient | 253 | 253 |
| Most rows made, over the orders that end: median, most | 4, 6 | 4, 6 |
| Most rows left at any moment | 4, 6 | 4, 6 |
| Rows at the end | 1, 2 | 1, 1 |

- **13 of the 45 lose a guard before the first link**, 12 because the numbers are natural and one for a better bound.
- **The 13 other requests of step M25**, which have bounds, stay refused in all 70 orders.
- The lists are short here from the start, so there is little to leave out.

## 4. The larger systems

Rows in the orders that step M35 ends too: median, 99%, most. "Made" counts a list before any of its rows goes, and the guards at the start.

| Set | Made: step M35 | Made: simple | Left at any moment: simple | At the end: step M35 | At the end: simple |
| --- | --- | --- | --- | --- | --- |
| Coefficients up to 1 | 5, 24, 85 | 5, 11, 24 | 4, 8, 12 | 3, 24, 85 | 1, 5, 7 |
| Sparse | 7, 42, 195 | 6, 14, 29 | 6, 10, 16 | 4, 42, 195 | 1, 5, 8 |
| Differences | 8, 28, 100 | 7, 12, 17 | 6, 10, 12 | 4, 27, 100 | 1, 2, 2 |

**What each case gives by itself**, in the sparse set:

| | Made: 99%, most | Orders gained |
| --- | --- | --- |
| Duplicates | 34, 132 | 3 |
| Weaker bounds, duplicates included | 18, 37 | 3 |
| Natural numbers | 24, 79 | 11,203 |
| All three | 14, 29 | 11,203 |

The three orders are those of step M35's five refusals for the limit that then come to the end. The other two are now refused for a coefficient. **All further gains come from rows that always hold.**

| Requests where every, some or no order ends | Step M35 | Simple rules |
| --- | --- | --- |
| Fresh, coefficients up to 2 | 1, 22, 1,977 | 7, 36, 1,957 |
| Coefficients up to 1 | 485, 776, 739 | 604, 837, 559 |
| Sparse | 247, 1,003, 750 | 393, 1,100, 507 |
| Differences | 1,000, 0, 0 | 1,000, 0, 0 |

## 5. What needs more than these rules

| To leave out a row, one has to | Example, kept by `simple` | Requests of the 45 with an order that ends |
| --- | --- | --- |
| (the simple rules) | | 4 |
| compare different left sides, coefficient by coefficient | `x ≤ 2` beside `x + y ≤ 2` | 5 |
| divide a row and round | `2x ≤ 3`, which is `x ≤ 1` | 6 |
| combine several rows, over the rational numbers | `x ≤ z` beside `x ≤ y`, `y ≤ z` | 9 |
| do both | | 15 |

- **The first is proved here as a second rule**, `pointwise`, and runs in the same driver. In the sparse set it brings the most rows made from 29 to 22, and the orders that end from 50,980 to 71,807.
- **The other three are only in the Python script.** Each reaches some requests by making or keeping rows with smaller coefficients, and by leaving out the row that stops the driver. A certificate for a combination would be a list of multipliers, as in step M25.
- **30 of the 45 stay refused even then**, so they need remainders (steps M36 and M44) or another way.

## 6. What this suggests

- **P1. Use `simple` wherever step M35's chains are used.** It never does worse in rows or refusals, and the claims stay the same. I took no times.
- **P2. Consider `pointwise` instead.** It is proved, costs the same kind of comparison and helps more.
- **P3. Divide rows before comparing them.** It is the smallest step that reaches more of the 45, and `div` in step M23 has the rounding already.

These are for the next design round. Step M43, on the order, doesn't build on this step.

## 7. Checks, trusted inputs, and what is open

**Commands:** `lake build Cleap.Bridge.M42Tests`; `scripts/m42/run.sh DIR` (two minutes on 4 cores, after `lake build`).

**Checks of the runs:** the script computes each reply again with its own code, for all orders and all six ways, and they agree: the reason, the numbers of rows, the last rows and the completed point. It also checks `run_of_run`, `run_perm` and `run_lift_same` on each request.

**Run locally**, all with exit code 0, on Lean 4.36.0, with main acc4e67 merged: `lake build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the seven `scripts/check-*.sh`, and `mypy --strict` on the new script.

**Compiler settings:** the package's own, through Lake, with `backward.match.sparseCases = false`. No times are reported.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M42Tests`. No hole, choice or audit exception.

**Trusted:** Lean's kernel, for every theorem and every example of `M42Tests`. **Finite checks, not proofs:** sections 3 to 5, on generated systems. They say nothing of real queries.

**Open:** the time that the comparisons take; rows that need several others; left sides that are written with fewer coefficients, which `simple` takes for different ones. The rows of a request always have all of them.
