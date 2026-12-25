# Report: step M35 (several hidden unknowns taken out one after another)

25 December 2026 · brief: `doc/TASK-LEAN-AFTER-588.md`, M35 · base: main 9d7dc1e, Lean 4.36.0 · experiment: `Cleap/Bridge/M35Chain.lean` · tests: `M35Tests.lean` · measurement: `scripts/m35` · trace: `doc/trace/M35.md`

**Step M29's elimination can be repeated, and the result stays exact for any number of hidden unknowns.** The last rows hold for some visible numbers exactly when hidden numbers exist that complete them to a solution of the first rows.

- **The order makes no difference to the result** (`run_perm`), where both orders come to an end. The hidden numbers that are found can differ.
- **The order does decide whether the end is reached.** One order can leave a coefficient of two where another doesn't, so a refusal is about the order and not about the request.
- **On the 45 difficult requests it helps with four**, those that step M29 already named. For the other 41 every order is refused.
- **The rows grow little where all coefficients stay at 1**: from a median of 7 to a median of 7 at the largest moment, in the sparse systems. The most is 195.

No rule, table, finder or default is changed by this step.

## 1. What is proved

`Chain rows out` is a list of eliminations that leads from `rows` to `out`. Each link has a place and the proof that step M29 supports the unknown there **in the rows of that moment**. A chain with an unsupported coefficient can't be written down.

| Theorem | Says |
| --- | --- |
| `lift_holds` | visible numbers that satisfy the last rows, with the hidden ones put back, satisfy the first rows |
| `forget_holds` | the visible part of a solution of the first rows satisfies the last ones |
| `visible_iff` | both together, for a chain of any length |
| `same_visible` | chains that keep the same unknowns have the same visible relation |
| `empty_iff` | the last rows have a solution exactly when the first ones do |
| `derives_iff_visible` | for a term whose result is the first unknown (step M29's `FirstResult`): its values are exactly the first numbers of the solutions of the last rows |

**Places.** A link counts among the unknowns that are still there. `Chain.kept` maps what is left to the original places, in their original order (`forget_eq_kept`), and `Chain.Fits` says that each place is one of those unknowns.

**Hidden numbers.** `Chain.lift` puts them back in reverse order. Each is the least that works for the numbers that are there already.

**The driver.** `run limit n order rows` takes original places, and works out the relative ones. It gives a chain, or the reason why it stopped.

| Reason (`Stop`) | When |
| --- | --- |
| `unsupported` | a coefficient other than 0, 1 and -1 in the rows of that moment, with the row and the coefficient |
| `absent` | the place isn't an unknown, or was taken out before |
| `rows` | the next list would be longer than the limit, with the length it would have |

The length is computed before the list is made (`project_length`), and no list of a chain is longer than the limit (`run_counts`). `run_iff` and `run_perm` are `visible_iff` and `same_visible` for the driver.

## 2. Examples and controls

`a` is visible, `t` and `s` are hidden.

| Example | Rows | Result | Theorem |
| --- | --- | --- | --- |
| No upper bound anywhere | `s ≤ t`, `t + s ≤ a`, `1 ≤ s` | `s`, then `t`: the values of the term are exactly the numbers from 2 on | `atLeastTwo_out`, `atLeastTwo_values` |
| The other order | the same | `t`, then `s`: `2s ≤ a` appears, and the driver refuses | `other_order` |
| A refusal isn't emptiness | the same, and with `a ≤ 1` | refused with the same reason, though one has solutions and the other has none | `refused_both` |
| A two that goes away | `2s ≤ t`, `t ≤ s + a`, `1 ≤ s` | `s` first is refused at the start; `t` first makes it supported | `becomes_supported` |
| Two orders | `a ≤ t + s`, `t ≤ a`, `s ≤ a`, `a ≤ 3` | one relation; at 3 the solutions are (3, 3, 0) and (3, 0, 3) | `shared_relation`, `shared_points` |
| A place twice, or none | the same | refused | `places` |
| An unknown in no row | `a + 1 ≤ t`, `a ≤ 2` | the rows stay as they are, and it comes back as 0 | `unused_out` |
| The visible unknown in the middle | the same | `kept` names `t` | `middle_kept` |
| Original places used as they are | `a ≤ t`, `t ≤ s` | the second link takes nothing out, and the value 3 would be lost, wrongly. `Fits` excludes this | `raw_places` |
| The limit | six rows around `t` | 12 rows needed; refused with a limit of 11 | `limited` |

**Neither of the two solutions is the smaller one.** Step M29's witness is the least for one unknown. For several there is no least solution in general, so the answer to "which hidden numbers?" depends on the order.

## 3. Where it ends

**A sum of two rows can have a coefficient of two.** The first example has only ones, and one elimination makes a two. So supported coefficients at the start say nothing about later ones, and the driver looks again before each link.

**Rows that compare two unknowns never do that.** In the set `difference` each guard has one coefficient 1 and one -1, and all 50,994 orders came to an end. This is a measurement here and not a theorem of this step.

## 4. The measurement

`scripts/m35/run.sh` takes out all unknowns but the first, in every order, with a limit of 200 rows. The rows are those that Lean builds from the original term. The previous requests are those of step M25, here without the requested value. The four other sets have fixed seeds. The seeds and shapes were chosen before the first run.

| Set | Requests | Every order ends | Some orders end | None |
| --- | --- | --- | --- | --- |
| The 45 without a bound (step M25) | 45 | 1 | 3 | 41 |
| The 13 with a bound | 13 | 0 | 0 | 13 |
| Fresh, coefficients up to 2 | 2,000 | 1 | 22 | 1,977 |
| Fresh, coefficients up to 1 | 2,000 | 485 | 776 | 739 |
| Sparse, two or three ones in a guard | 2,000 | 247 | 1,003 | 750 |
| Differences | 1,000 | 1,000 | 0 | 0 |

- **The four of the 45** are `B:3038`, `B:6062`, `B:8319` and `B:17923`. Their values are 0 to 8, from 1 on, all, and from 3 on. The requested value 3 is one in each. They had solutions by step M21 before, so what is new is the whole set of values.
- **Trying another order is worth it.** In the two sets with ones, 1,779 requests have an order that ends and another that is refused, or that goes over the limit.
- **In 21 of the 23 fresh requests with an order that ends, a hidden coefficient was above one at the start**, as in `becomes_supported`.

**Growth.** The largest number of rows at any moment, over the orders that end. "Tidy" is the same computation where a row is left out if it always holds, or if another with the same coefficients says more. Only the Python script does that.

| Set | Guards at the start: median, most | Rows: median, 99%, most | Tidy: median, 99%, most |
| --- | --- | --- | --- |
| The 45 | 4, 5 | 4, 6, 6 | 3, 6, 6 |
| Coefficients up to 1 | 6, 7 | 4, 24, 85 | 3, 8, 12 |
| Sparse | 7, 9 | 7, 42, 195 | 5, 10, 16 |
| Differences | 7, 9 | 7, 28, 100 | 5, 10, 12 |

Five orders of the sparse set needed more than 200 rows. **Most of the growth is rows that say nothing new**: tidied, no order had more than 16.

**Checks of the runs.** The script computes each of the 197,382 replies again with its own code, and they agree: the reason, the lengths, the last rows and the solution. For each request all orders that end allow the same values, and each solution that `lift` makes satisfies the original guards.

This is a finite computation on generated systems. It says nothing of real queries.

## 5. What this suggests

- **P1. Leave out rows that say nothing new, after each elimination.** The proof is short, for each such row follows from another or from the numbers being natural. By section 4 this keeps the lists near their length at the start.
- **P2. Choose the order by looking ahead.** Before each link the driver could take an unknown that is supported now, and go back when it runs into a refusal. By `run_perm` the choice can't change the result.
- **P3. Coefficients above one** stay the main obstacle: 41 of the 45. That needs remainders, which is the subject of M36.

## 6. Checks, trusted inputs, and what is open

**Commands:** `lake build Cleap.Bridge.M35Tests`; `scripts/m35/run.sh DIR` (half a minute).

**Run locally**, all with exit code 0, on Lean 4.36.0 and main 9d7dc1e with this step: `lake build --wfail` (2,206 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, `import-bounds.py`, `gen-e3-company.py --check`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, through Lake, with `backward.match.sparseCases = false`. No times are reported.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M35Tests`. No hole, choice or audit exception.

**Trusted:** Lean's kernel, for every theorem and every example of `M35Tests`. **Finite checks, not proofs:** section 4, where the driver runs as compiled code.

**Open:** coefficients other than one; a proof that some class of rows never leaves the ones; the choice of the order.
