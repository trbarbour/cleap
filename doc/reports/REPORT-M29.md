# Report: step M29 (a finite range of values with a hidden unknown that no row bounds)

25 December 2026 · brief: `doc/TASK-LEAN-AFTER-554.md`, M29 (PR 562) · base: main 699aec04, Lean 4.36.0 · experiment: `Cleap/Bridge/M29Range.lean` · tests: `M29Tests.lean` · measurement: `scripts/m29` · trace: `doc/trace/M29.md`

**Yes. The values of a query can be certified, all of them, although a hidden unknown has no upper bound.** The hidden unknown is taken out of the rows first, and only the others need a finite range.

- **The projection is exact in both directions** (`project_iff`), where the hidden unknown has the coefficients 0, 1 and -1 only. The largest lower bound, zero among them, works for all the rows at once, and it is the least number that does.
- **The result is a table that is proved to be complete.** It has a point of the original rows for each value that the query gives. A value without a point, or beyond the end of the table, isn't a result (`certify_iff`, `derives_iff_table`).
- **An example that step M25 refuses** for every certificate now has its exact values: 0, 2, 4 and 6.
- **On the generated requests it doesn't help yet.** Of the 45 that step M25 can't bound, taking out one unknown gives a finite range for none.

No rule, table, finder or default is changed by this step.

## 1. Taking the hidden unknown out

Write `t` for the hidden unknown. `split` sorts the rows by its coefficient:

| Coefficient | The row says | Kept as |
| --- | --- | --- |
| 0 | nothing about `t` | `free` |
| -1 | `t` is at least some value of the others | `lowers` |
| 1 | `t` is at most some value of the others | `uppers` |
| any other | | refused, with the row and the coefficient |

`Parts.project` has the rows for the others: the free ones, each upper bound against zero, and each lower bound against each upper bound.

| Theorem | Says |
| --- | --- |
| `split_iff` | the parts say exactly what the rows say |
| `Parts.At.project` | from the rows to the projection: a `t` that works gives the projected rows |
| `Parts.at_witness` | from the projection to the rows: the largest lower bound, with zero, works |
| `project_iff` | both: the projected rows hold at `y` exactly when some `t` completes `y` to a solution |
| `Parts.At.witness_least` | every `t` that works is at least the witness |

**Bounds that are missing** need no case of their own (`missing_bounds`). Without a lower bound the witness is zero. Without an upper bound nothing is added to the free rows. A hidden unknown in no row changes nothing.

**When is the hidden unknown unbounded?** At a point of the projection, exactly when no row bounds it from above (`unbounded_iff`). So where the others have a finite range, an unbounded hidden unknown has only lower bounds, and those say nothing about the others. In that case the step comes down to leaving out its rows, and putting the witness back at the end. The pairs of a lower and an upper bound do their work where the unknown is bounded.

## 2. The table

`certify` takes the rows, the place of the hidden unknown, multipliers for the others and a limit of work for each value.

1. It takes the hidden unknown out.
2. It deduces a side for each of the others by step M25's check, now from the projected rows.
3. For each value of the first unknown, from 0 up to its side, it goes through the others.
4. It puts the witness into each point that it finds.

**The reply is a complete table, or the reason why there is none** (`Reply`, `Stop`): the place isn't an unknown, an unsupported coefficient, no side, or the work was used up. None of these reasons says anything about a value.

| Theorem | Says |
| --- | --- |
| `certify_point` | a point of the table satisfies the original rows, `t` among them, and begins with its value |
| `certify_iff` | some solution of the original rows begins with `v` exactly when the table has a point at `v` |
| `derives_iff_table` | the term gives the total value `v` exactly when the table has a point at it |

**The grammar** of the last one (`FirstResult`): every public value is total, and the result is the innermost unknown alone. The first unknown can't be the hidden one, by the form of the argument.

## 3. Examples and controls

| Example | Rows | Result | Theorem |
| --- | --- | --- | --- |
| No upper bound | `a = 2b`, `b ≤ 3`, `a + 1 ≤ t`, `5 ≤ t + b` | step M25 refuses every certificate; the values are 0, 2, 4, 6 and no others | `doubles_blocked`, `doubles_table`, `doubles_values` |
| One witness for several rows | `a ≤ t`, `3 ≤ t`, `t ≤ 2a`, `a ≤ 4` | 2, 3, 4. At 1 each row can be met alone, but `3 ≤ t` and `t ≤ 2a` share no `t` | `between_table`, `between_values` |
| The pairs left out | the same | 1 would pass, wrongly | `between_pairs` |
| Contradictory bounds | `3 ≤ t`, `t ≤ 2`, `a ≤ 1` | every value excluded, by the search and by the pair's row alone | `contradictory_table`, `contradictory_values` |
| A coefficient of two | `a = 2t`, `a ≤ 3` | refused with its row | `halved_refused` |
| The same, treated as one | | the projection would allow 1, and no `t` completes it | `halved_unsound` |
| Other refusals | | a wrong place, a side that isn't there, too few multipliers, too little work | `refusals` |
| A public number | `a ≤ p`, `a + 1 ≤ t` | 0 to `p`; without a public value the term is outside the grammar | `upTo_tables`, `upTo_at_two` |

In the first example the odd values lie inside the range and are excluded, so the table isn't an interval.

## 4. On the generated requests

`scripts/m29/measure.py` takes the 58 requests that step M17 left open, with step M25's own exact arithmetic for the sides. It asks for a hidden unknown with supported coefficients, other than the first one, and whether the others then have a finite range.

| | Bounded already (13) | Unbounded (45) |
| --- | --- | --- |
| No unknown can be taken out, for its coefficients | 11 | 37 |
| A finite range after one | 2 | **0** |
| After two, or three | 0 | 3, and 1 |
| No finite range either way | 0 | 4 |

- **The coefficients are the first obstacle.** These requests have coefficients up to 3, so a unit column is rare. The four that become finite are all in set B, whose coefficients are at most 1.
- **More than one unknown is unbounded** in those four. `certify` takes out one. Doing it again is possible while the sums of rows keep the coefficients at 1.
- By step M25 the four have solutions (`B:3038`, `B:6062`, `B:8319`, `B:17923`, each at 3), found by step M21. So no new exclusion comes from here.

This is a finite computation in Python about generated systems. It says nothing of real queries.

## 5. What this suggests

- **P1. Take out several unknowns one after another.** `project_iff` can be used again on its own result as long as the coefficients stay 0, 1 and -1. This needs a list of places and a composed witness, and no new idea.
- **P2. For larger coefficients the bounds need a remainder.** From `2t ≥ x` and `2t ≤ y` one needs a multiple of 2 between them, and not only `x ≤ y`. That is a different theorem.

## 6. Checks, trusted inputs, and what is open

**Commands:** `lake build Cleap.Bridge.M29Tests`; `python3 scripts/m29/measure.py` (3 seconds, without packages).

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail` (2,140 jobs, on main c38e3fc with this step); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, `import-bounds.py`, `gen-e3-company.py --check`; `mypy --strict` on the script. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, through Lake, with `backward.match.sparseCases = false`. No times are reported.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M29Tests`. No hole, choice or audit exception.

**Trusted:** Lean's kernel, for every theorem and every table of `M29Tests`. The multipliers are supplied by hand and checked. **Finite checks, not proofs:** section 4.

**Open:** more than one hidden unknown, and coefficients other than one.
