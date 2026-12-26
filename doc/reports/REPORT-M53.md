# Report: step M53 (several hidden unknowns with mixed coefficients, while rows suffice)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-654.md`, M53 · base: main 790d90cb, Lean 4.36.0 · experiment: `Cleap/Bridge/M53Mixed.lean` · tests: `M53Tests.lean` · measurement: `scripts/m53` · trace: `doc/trace/M53.md`

**Hidden unknowns with any coefficients now go one after another, for as long as only rows are left.** Whatever ends the chain, what comes back is exact.

- **28 of the 33 mixed requests come to the end in some order**, and 20 in the written order. A first step was there for 30 and 23. Step M35 completes none of them.
- **Of all 45 requests without a bound 39 are complete**, against 4 with step M35. The last rows then say exactly which values the term has.
- **At a condition on remainders the chain ends and keeps the condition.** No solution is lost or gained, and the unknowns that are left can still be asked about.
- **The order matters more than before.** Only 5 of the 33 complete in every order.

**Recommendation:** use this driver in place of step M35's where coefficients above one occur, and search for the order (P1). No rule, table, finder or default is changed by this step.

## 1. What is proved

The driver `run limit n order rows` takes the original places of the unknowns that go. Each link is step M44's `takeOutAny`. The driver goes on exactly when every need that is left is a row (`rowsOnly`). A chain holds the proof of this for each link, and a `residual` end holds the proof that it fails.

| Theorem | Says |
| --- | --- |
| `rowsOnly_iff`, `rowsOnly_none` | the rows say what the needs say; it refuses exactly where there is a condition on remainders |
| `outcome_iff` | **for every end**: what is left holds at `y` exactly when `y` is the visible part of a solution of the original rows |
| `lift_solution` | the hidden numbers, put back through all links, make a solution, and the visible numbers stay as they are |
| `run_iff`, `run_kept`, `run_order` | the same in original places; which places are kept; the order is what is out and then what isn't |
| `run_perm` | two orders that took out the same unknowns leave the same relation, with any limits and ends |
| `empty_iff` | what is left has a solution exactly when the original rows have one |
| `run_absent`, `run_counts` | a place is refused only if it isn't an unknown or is out already; no list of rows is longer than the limit |
| `run_extends` | where step M35 comes to the end, this driver does too, with the same rows |
| `derives_iff_visible` | the values of a term in step M29's grammar, from what is left, whatever the end |

The number of unknowns is part of a chain's type. So a link with a wrong place can't be written, and step M35's side condition `Fits` isn't needed.

## 2. The four ends

| End | Is the unknown out? | What is left |
| --- | --- | --- |
| `complete` | all of the order are | rows |
| `residual` | yes | rows and conditions `parity l u`: a multiple of the magnitude lies between two bounds |
| `wide` | no | the rows before it. The needs would be more than the limit, and they aren't made |
| `absent` | there is none | the rows before it |

**No end says that there is no solution.** The links before the end are kept in each case.

**The driver can end too early.** It goes by the form that step M44 gives a need. In `a ≤ 2t ≤ 3a` every `a` has a `t`, so no row is needed, but the driver ends there (`loose_stops`). In `a ≤ 2t ≤ b` the end is unavoidable: no list of rows says it (`late_real`, from step M36's `no_rows`).

## 3. Examples and controls

| Example | Rows | Result | Theorem |
| --- | --- | --- | --- |
| Two mixed columns | `1 ≤ s ≤ 2t`, `2t + 3s ≤ a` | first `s`, then `t`: magnitudes 3 and 6, every value from 5 on, proved for the term | `five_out`, `five_values`, `five_points` |
| The same, first `t` | | ends at once with `s ≤ 2t ≤ a - 3s`; `s` is still there | `five_stops` |
| **A dropped condition** | the same | a broken driver goes on with the rows and allows the value 3, which the term doesn't have | `careless_wrong` |
| The first real condition | `a ≤ 2t ≤ b`, `s ≤ t` | `s` goes with rows only, `t` leaves the condition; (1, 1) is refused, (1, 2) isn't | `late_stops`, `late_real`, `late_points` |
| Two orders | `a ≤ 2t + 3s` | the same relation; for `a = 6` the numbers `t, s` are 3, 0 or 0, 2, each the least at its link | `either_relation`, `either_points` |
| Past step M35 | `s ≤ t`, `t + s ≤ a`, `1 ≤ s` | first `t`: step M35 refuses, this goes on with the magnitude 2 | `farther` |
| Places | a place twice, one that no unknown has | ends there, with the links before it | `places` |
| An absent column | | magnitude 1, the rows stay, the number is 0 | `unused_out` |
| The limit | | the number of needs is given | `limited` |

## 4. The measurement

`scripts/m53/run.sh` takes all unknowns but the first out, in every order, with at most 200 rows. The requests are step M44's, from the same seeds. The rows are those that Lean builds from the original term. A few counts were added after the first run, and the script names them.

**The requests of step M25 without a bound**, each with three hidden unknowns:

| | Mixed, 33 | The other 12 | All 45 |
| --- | --- | --- | --- |
| First link leaves only rows, in some order | 30 | 12 | 42 |
| … in the written order | 23 | 8 | 31 |
| **Complete, in some order** | **28** | 11 | **39** |
| … in the written order | 20 | 8 | 28 |
| … in every order | 5 | 8 | 13 |
| Complete with units only, as in step M35 | 0 | 4 | 4 |

- The 33 requests come from 21 systems, and 17 of these complete.
- **The five mixed ones that don't complete:** in three no first link leaves only rows. In two the second link leaves a condition.
- One of the other 12 has all three unknowns out, but the last one leaves a condition. Its answer is exact too.
- **Of the 28, 25 allow every value.** In all complete orders of the 33, 124 of the 270 links had bounds from both sides. The others lose the rows of the unknown, or keep only its bounds against zero.
- **Numbers grow.** The largest magnitude in a complete order has the median 60 for the 33, and the most is 720,720. In the same system another order needs only 12.

**Made systems**, 2,000 each, with one to three hidden unknowns:

| | Coefficients up to 3 | Coefficients up to 9 |
| --- | --- | --- |
| First link leaves only rows, in some order | 1,541 | 897 |
| **Complete, in some order** | **1,166** | **611** |
| … in the written order | 940 | 439 |
| Complete with units only | 20 | 0 |
| All out, rows or a condition | 1,578 | 1,171 |
| Largest magnitude: median, 95%, most | 6, 2,520, about 3 · 10¹¹ | 60, 1,261,260, about 10¹⁷ |
| Rows at most: median, 95%, most | 4, 11, 57 | 3, 7, 18 |

One order of one system ended at the limit of 200 rows.

**Checks of the runs.** The script computes each of the 12,377 replies again with its own code, and they agree: the end, the magnitudes, the needs, and the points put back for visible numbers up to 3. It tries each point on the original guards. Where the reply has no point, a search through hidden numbers up to 6 finds none.

This is a finite computation on generated systems. It says nothing of real queries.

## 5. The boundary, and what this suggests

The chain ends where a need is a condition on remainders. It doesn't search for an order and has no way on from the condition.

- **P1. Search for the order**, as step M43 does for step M35. The written order completes 20 of the 33, some order 28. The size of the magnitudes should count in the choice, not only the number of rows.
- **P2. Divide each row by its common divisor between links** (step M52's subject). The last rows of the first example are all multiples of 3.
- **P3. Go on from a condition by cases of the remainders** (steps M36, M45 and M55), but only where the magnitude is small.
- **P4. A test for conditions that say nothing new**, as in `a ≤ 2t ≤ 3a`. I didn't count how often that occurs.

## 6. Checks, trusted inputs, and what is open

**Commands:** `lake build Cleap.Bridge.M53Tests`; `scripts/m53/run.sh DIR` (under a minute after `lake build`).

**Run locally**, all with exit code 0, on Lean 4.36.0 with this step on main after PR 695: `lake build --wfail` (2,317 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, `import-bounds.py`, `gen-e3-company.py --check`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b`, `c` and `d`.

**Compiler settings:** the package's own, through Lake, with `backward.match.sparseCases = false`. No times are reported.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M53Tests`. No hole, choice or audit exception.

**Trusted:** Lean's kernel, for every theorem and every example of `M53Tests`. **Finite checks, not proofs:** section 4, where the program runs as compiled code.

**Open:** the five mixed requests that don't complete; a chain that goes on after a condition.
