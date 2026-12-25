# Report: step M23 (requests that only fractions satisfy, by integer rounding)

24 December 2026 · brief: `doc/TASK-LEAN-PARALLEL-501.md`, M23 (PR 526) · base: fc30442 (the fixed baseline), Lean 4.36.0 · model and proofs: `Cleap/Bridge/M23Round.lean` · client: `M23Client.lean` · tests: `M23Tests.lean` · measurement: `scripts/m23` · trace: `doc/trace/M23.md`

**Yes. Short derivations with rounding exclude all ten requests that no sum of rows can.** They have 4 to 12 lines, and Lean's kernel checks each in under 65 ms.

- **The review's prediction holds exactly.** Of the 900 value requests, 842 fall without rounding, 849 if the given rows are rounded, and 852 if derived rows are too.
- **That settles all 900.** For each of the other 48, `summary.py` finds whole numbers that satisfy every row. So the value is a result there.
- **For "no result at all" rounding adds 5 systems on A to C and 26 on E** to those that the same search finds without it.
- **All 1,469 recorded derivations are theorems of the kernel**, with axioms `propext` and `Quot.sound` at most.

No rule, table, certificate or default is changed. Whether a table should have such a rule is Tim's decision (section 6).

## 1. One division (M23.1)

If `d > 0` divides every coefficient of `a`, then for whole numbers `a·x + k ≤ 0` holds exactly where `(a/d)·x + ⌈k/d⌉ ≤ 0` does (`divide_iff`). The arithmetic is that of step M11, which divides a single guard to get an edge.

| Case | What happens | In `M23Tests` |
| --- | --- | --- |
| Negative constant with a remainder | `-7 / 2` goes up to `-3` | `ceil_values` |
| Positive constant | `7 / 2` goes up to `4` | `ceil_values` |
| Divisor 1 | the row stays as it is | `divide_one` |
| Zero coefficients | sound, and never needed: `7 ≤ 0` becomes `4 ≤ 0` | `constant_rows` |
| Divisor 0, or one that leaves a remainder | refused, with the coefficient | `wrong_lines`, `no_divisor` |

A constant contradiction isn't a division. The end of a derivation reads it: no coefficient is negative, and the constant is positive (`ends`).

## 2. The format and its check (M23.2)

A derivation is a list of lines and the name of the row that can't hold. Each line has the row it derives, and one of two rules:

- **a sum** of rows, each with a multiplier;
- **a division** of one row.

A line may name rows of the request, lines before it, and `0 ≤ y` for an unknown. This is the first case of the brief, A:10830 at 0:

```
2·row 4 + row 2     -2y - 2z + 7 ≤ 0
that / 2            -y - z + 4 ≤ 0
2·row 5 + row 3     2y + 2z - 7 ≤ 0
that / 2            y + z - 3 ≤ 0
both added          1 ≤ 0
```

`check` works out every line again, and compares. It gives nothing, or the place and the reason: a missing row, a row of another length, a line that isn't earlier, a negative multiplier, a divisor 0, a remainder, another row than the one written, or an end that can hold.

| Statement | Theorem |
| --- | --- |
| An accepted derivation leaves no natural numbers for the rows | `check_sound` |
| With the rows of a requested value, built from the request, it excludes that value, if it is total | `value_excl` |
| With the guards alone it excludes every value | `guards_excl` |
| A derivation about a value that names no row of its equation is one about the guards alone | `check_append`, `guards_of_value` |
| Where the value is a result, every derivation is refused | `checkValue_of_derives` |
| Putting the requested number in for its unknown keeps exactly the same solutions | `subst_iff` |

**The substitution is no rule of its own.** It is a sum with one of the equation's two rows: "at most" for a positive coefficient, "at least" for a negative one. That is why both are needed. `one_direction` has a row that changes its meaning if only one of them holds.

**Two choices.**

- *Each line has its row written down.* It could be left out, since the check computes it. With it a derivation can be read, and an error is reported where it was made.
- *Divisions are exact.* For natural numbers one could also round the coefficients down. That is what happens if parts of `0 ≤ y` are added first, and the format can do that.

## 3. The 900 requests, and the ten (M23.3)

The search is an elimination with at most 500 rows and 500 combinations. The requested number is put in first, and the other unknowns go in their order. It isn't trusted: `check` and a second check in Python accept every derivation.

| Rounded | Excluded | Predicted |
| --- | ---: | ---: |
| Nothing | 842 | 842 |
| The given rows, after the number is put in | 849 | 849 |
| Those, and every combination | 852 | 852 |

Nothing is lost by rounding more. No search met a limit.

| Request | Needs | Lines | Divisions | Depth | Largest number |
| --- | --- | ---: | ---: | ---: | ---: |
| A:10830 at 0 | given rows | 5 | 2 | 3 | 7 |
| A:645 at 3 | derived rows | 10 | 2 | 5 | 14 |
| A:1895 at 3 | given rows | 7 | 1 | 5 | 7 |
| A:8533 at 0 | given rows | 7 | 1 | 4 | 5 |
| A:9648 at 0 | given rows | 6 | 1 | 5 | 7 |
| A:13958 at 0 | derived rows | 12 | 3 | 6 | 66 |
| A:17996 at 0 | given rows | 8 | 1 | 4 | 17 |
| A:18624 at 0 | given rows | 4 | 1 | 3 | 12 |
| A:15036 at 3 | given rows | 8 | 1 | 4 | 15 |
| C:4679 at 3 | derived rows | 9 | 2 | 5 | 110 |

`named_excl` proves both halves for each of the ten: the value isn't a result, and **no list of multipliers can show it**. For the second half each request has a point in fractions that satisfies its rows. "Derived rows" means that this search finds nothing without them. That no other derivation exists isn't proved.

**A:10830 has no result at all.** Two of its guards say that twice a sum is 7. `seven_none` has the derivation from the guards alone, in 3 lines. The one in the table names the equation, and is refused as a proof about the guards (`needs_equation`).

**Refused derivations**, on a query from the public commands (`oddRest`, which asks for `w + 2u + 2v = 7`):

| Changed | Reply | In `M23Tests` |
| --- | --- | --- |
| Asked for 1, which is a result | every derivation refused | `odd_one` |
| The derivation of 0, asked for 1 | line 0 is another row | `wrong_request` |
| A later line as the parent, or the line itself | not earlier | `wrong_lines` |
| A negative multiplier | refused | `wrong_lines` |
| A constant rounded down | the right row is given | `wrong_lines` |

The table leaves the value 0 of `oddRest` open today (`odd_zero`).

## 4. No result at all

The requests are those of `scripts/m17/outcomes.tsv`, from their guards alone. "Fewest" eliminates the unknown that leaves the fewest rows.

| Set | Order | Nothing rounded | Given rows | Every row | Stopped |
| --- | --- | ---: | ---: | ---: | ---: |
| A to C, 311 | as given | 194 | 197 | 198 | 0 |
| A to C, 311 | fewest | 194 | 197 | **199** | 0 |
| E, 562 | as given | 329 | 340 | 353 | 93 |
| E, 562 | fewest | 392 | 406 | **418** | 15 |

The three numbers of the review for E hold too, with its 15 stops.

- **On A to C this is all there is**: step M17 found results for the other 112, by Z3.
- **On E it isn't.** By the counts of step M17, 452 of the 562 have no result. So 34 are missed here, and at most 15 of them because of the limits. At least 19 searches ended without a derivation where there is no result. I didn't look at which ones, nor whether a longer derivation exists.

## 5. Sizes and time (M23.4)

`derivations.tsv` has one derivation for each request that has any, with the least rounding that is enough. All 1,469 were checked in the kernel, one after another, in 54 s in all. The time includes building the rows from the query.

| Requests | Rounding | Count | Lines, median and most | Depth | Shared lines, most | Kernel, median and most |
| --- | --- | ---: | --- | --- | ---: | --- |
| Values | none | 842 | 4, 10 | 3, 4 | 3 | 33 ms, 68 ms |
| Values | given rows | 7 | 7, 8 | 4, 5 | 1 | 37 ms, 62 ms |
| Values | every row | 3 | 10, 12 | 5, 6 | 2 | 50 ms, 60 ms |
| Any result | none | 586 | up to 15 | up to 5 | 4 | 31 ms, 93 ms |
| Any result | given rows | 17 | up to 8 | up to 6 | 2 | 31 ms, 58 ms |
| Any result | every row | 14 | up to 14 | up to 7 | 3 | 41 ms, 67 ms |

- **Numbers get smaller with rounding.** The largest is 63,360 without it and 110 in the derivations that need it. These are different requests, so this is no measure of the effect.
- **The search takes 1.3 ms at most**, and mostly under 0.05 ms, in compiled code.
- **Few lines are shared**, so written-out trees would do for these sizes. The format has numbered lines all the same, since a tree repeats a shared part each time.

**Failures:** none in the replay. The control, one constant raised by 1, is refused.

## 6. What this would mean for a table

1. **A separate certificate is enough.** The multipliers of step M15 stay as they are, and this format is asked only where they fail. On these sets that would be 10 values and 31 systems, so the gain is small and complete for the values.
2. **An adopted rule would need its own account of exactness.** A satisfied system rules out every derivation (`check_of_sol`). A search that ends without one says nothing, as E shows.
3. **I'd wait for the bounded search of step M25** before deciding, since it answers the same ten requests in another way.

## 7. Acceptance and trust

| Brief | Evidence | Kind |
| --- | --- | --- |
| M23.1 | section 1 | theorems; examples for each case |
| M23.2 | section 2 | theorems for every query, value and derivation |
| M23.3, the ten and the refusals | section 3 | checked in the kernel, in `M23Tests` |
| M23.3, the 900 | section 3; `derivations.tsv`, `Replay.lean` | 852 kernel theorems outside CI; the 48 points are checked in Python only |
| M23.4 | sections 4 and 5 | measurements on fixed sets |

**Trusted:** Lean's kernel. The examples use `decide +kernel`. For the counts, also the generator of the systems, a copy of `scripts/m17`. The statements about the 112 and the 452 rest on Z3, by step M17. Nothing comes from an open pull request: the review's numbers were only compared at the end.

**Not claimed:** that every request without a result has a derivation, or that this search finds one if there is.

## 8. Checks

**To repeat the measurement**, after `lake build`: `scripts/m23/run.sh DIR`, then in `scripts/m23` `python3 summary.py DIR --freeze` and `lake env lean -j1 Replay.lean`.

**Run locally**, all with exit code 0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`. **Left to CI:** the groups of `scripts/test-checks.sh`, and the self-tests of the integration scripts, none of which this step touches.

**Shared files touched:** `Cleap/Bridge/AuditAllImports.lean` and `Audit/InventoryExamples.lean`, regenerated by `lake exe inventory --write`.
