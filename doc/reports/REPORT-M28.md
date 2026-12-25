# Report: step M28 (for which values one derivation can be used again)

25 December 2026 · brief: `doc/TASK-LEAN-AFTER-554.md`, M28 (PR 562) · base: 699aec04 (the fixed main), Lean 4.36.0 · model and proofs: `Cleap/Bridge/M28Reuse.lean` · tests: `M28Tests.lean` · measurement: `scripts/m28` · trace: `doc/trace/M28.md`

**The question has an exact answer for every derivation of step M23.** Keep its rules, work its rows out again for another value, and the values for which it still excludes the request form a set that can be computed and checked in the kernel.

- **The set can have holes.** The derivation that excludes 0 from `w + 2u + 2v = 7` works for exactly the even values. Between 0 and 2 lies the result 1.
- **A hole needs a division and both rows of the equation.** Without either, two values settle all between them, and that is proved.
- **For most requests one check does for the whole set.** On the 852 recorded derivations about a value it takes 41 ms in the median, about as long as the check for one value.
- **None of these 852 sets has a hole.** Two hold for every value, so those requests have no result at all.

No rule, table, certificate or default is changed.

## 1. The idea

Of all the numbers in a derivation only the constants depend on the value. The coefficients don't, and neither does the question whether a divisor fits.

So write the value as `r + P·t` and treat `t` as one more unknown. Its coefficient stands in front of each row: the row `2u + 2v + (t - 7) ≤ 0` stands for one row at each `t`. The rules of step M23 then work on these rows as they are. A division must be exact for the coefficient of `t` as well. That is what the period `P` is for.

At the end there is one row for each remainder `r`, with a constant `k + s·t`. It can't hold where `k + s·t > 0` and no other coefficient is negative. For each remainder this gives no `t`, every `t`, all from some number on, or all up to one.

| Statement | Theorem |
| --- | --- |
| Working the rows out accepts a value exactly where some derivation with these rules is accepted by M23's `check` | `again_iff` |
| The set has a value exactly in that case | `reach_iff` |
| Each value of the set is excluded | `reach_excl`, `checkReach_excl` |
| The product of the divisors is always a period that is large enough | `reach_enough` |
| So every derivation that is accepted anywhere has its set found | `reachOf_complete` |
| The direction in which the values go on is the same for every remainder | `lastRow_remainder` |

Soundness goes through M23's `check` and `value_excl`, at each single value. Nothing is concluded from two values about a third.

## 2. Holes

| Rules | Holes | Proof |
| --- | --- | --- |
| No division | none | `sums_convex` |
| Divisions, "at most the value" not named | none, and every larger value is in the set | `up_closed` |
| Divisions, "at least the value" not named | none, and every smaller value is in the set | `down_closed` |
| Divisions and both rows | possible, but not within one remainder | `evens_iff`; `class_convex` |

**The example** is `even` from `M23Tests`. Its last constant is `⌈(v - 7) / 2⌉ + ⌈(7 - v) / 2⌉`, which is 1 for an even `v` and 0 for an odd one. The set is written `⟨2, [all, none]⟩`. With the period 1 it is refused, with the line and the remainder (`periods`).

`odd_results` puts this to use: this set, the set "from 8 on" of another derivation and four points settle the request for every value. The results are 1, 3, 5 and 7.

## 3. The cases of the brief

| Case | Result | In `M28Tests` |
| --- | --- | --- |
| Both boundaries | 8 is in the set, 7 is a result. "From 7" and "from 9" are refused | `boundary`, `wrong_sets` |
| Negative constant with a remainder | -5 divided by 2 goes up to -2 | `rows_at_two` |
| A genuine result | 1 lies between two excluded values | `no_interpolation` |
| Another divisor | 3 and 4 don't fit at any value, 0 is refused, 1 fits and excludes nothing | `divisors` |
| A line that is used twice | A:645, where the values are 0 to 3 | `named_sets` |

**There are three kinds of sets**, since the direction is shared by all remainders: every value from some number on, with perhaps some smaller ones; finitely many values; or whole remainders, as for `even`.

## 4. One value, and the request as a whole

These are two claims, with two theorems.

- `reach_excl` is about one value of the set.
- `reach_none` is about the request: if the set has every value, there is no result.

**`reach_none` reaches further than `guards_of_value`** of step M23. That theorem wants a derivation that names no row of the equation. The one of A:10830 names it, and M23 refuses it as a proof about the guards. Its set has every value, so it proves the same claim after all (`whole`). A:18624 is the second such case.

## 5. The recorded derivations

These are the 852 derivations about a value in `scripts/m23/derivations.tsv`.

| Rounding | Values in the set | Count |
| --- | --- | ---: |
| none | up to some value | 742 |
| none | from some value on | 100 |
| with divisions | up to some value | 8 |
| with divisions | every value | 2 |

114 sets have only the value 0. The least period is 1 for 848 of them. For the others it is 2, 2, 4 and 20, where the product of the divisors is 2, 2, 16 and 600.

**How far one derivation goes.** I ran M23's search for the same requests at the values 0 to 20. It excludes 8,259 besides the recorded ones, and the recorded rules cover 7,430 of them, 90%. The other 829 have a derivation with other rules. So a value outside a set may still be excluded.

## 6. Size and cost

A certificate is the rules and the set. The rows are left out, since the check works them out. For comparison, `Replay.lean` also checks one M23 derivation for each value of the set up to 20.

| | One certificate for the set | One derivation for each value up to 20 |
| --- | ---: | ---: |
| Theorems | 852 | 8,282 |
| Kernel, all | 37 s | 365 s |
| Kernel, median of one | 41 ms | 42 ms |
| Characters, all | 36,560 | 667,585 |

- **From two values on, the set was cheaper in all 738 cases.**
- **The cost grows with the period**, since each remainder is worked out. A:13958 has the period 20 and only the value 0. Its set takes 415 ms, against 63 ms for one derivation.
- **Failures:** none. The control, a set with one more value, is refused.

## 7. What this would mean for a table

1. A table that excludes a value could keep the certificate and answer the next value from it. Membership is one division and one comparison.
2. For a single value there is nothing to gain, and with a large period there is a loss.
3. A search could look for the derivation with `t` as an unknown from the start. I didn't try this, since the choice of the next unknown belongs to M27.

## 8. Acceptance and trust

| Brief | Evidence | Kind |
| --- | --- | --- |
| Reuse for sums and divisions, soundness by the existing check | sections 1 and 2 | theorems for every query, value and derivation |
| Boundaries, remainder, positive point, divisor, shared line | section 3 | checked in the kernel, in `M28Tests` |
| Holes | section 2 | theorems, and one example |
| Value and whole request apart | section 4 | theorems |
| Size and cost | section 6; `sets.tsv`, `Replay.lean` | 852 kernel theorems outside CI; times of one run |

**Trusted:** Lean's kernel. The examples use `decide +kernel`. For the counts, also the generator of the systems, from `scripts/m23`.

**Not claimed:** that a value outside a set is a result, or that another derivation with a larger set doesn't exist. Only requests for a natural number are covered.

## 9. Checks

**To repeat the measurement**, after `lake build`: `scripts/m28/run.sh DIR`, then in `scripts/m28` `M28_OUT=DIR lake env lean -j1 Replay.lean` and `python3 summary.py DIR`.

**Run locally**, all with exit code 0: `lake build --wfail`; `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`. **Left to CI:** the groups of `scripts/test-checks.sh`, and the self-tests of the integration scripts, none of which this step touches.

**Shared files touched:** `Cleap/Bridge/AuditAllImports.lean` and `Audit/InventoryExamples.lean`, regenerated by `lake exe inventory --write`.
