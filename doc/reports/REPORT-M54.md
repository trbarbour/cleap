# Report: step M54 (rows that follow from several others)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-654.md`, M54 (PR 692) · base: 790d90c, Lean 4.36.0 · definitions and proofs: `Cleap/Bridge/M54Combine.lean` · tests: `M54Tests.lean` · replay: `scripts/m54` · trace: `doc/trace/M54.md`

**A row can now be left out because several others together imply it, and only a certificate that Lean checks lets it go. All solutions and the hidden numbers stay the same. Of the 45 difficult requests, 9 then have an order that ends with exact certificates and 11 with rounding. Step M42's `pointwise` has 5. Dividing rows by their common divisor (step M52) also gives 9 and 11, with more orders and without a search.**

- **Two rows can't both go because of each other.** Each deletion is checked against the rows that are still there.
- **Rounding adds little**: 2 of the 270 orders of the 45, and at most 0.7% in the other sets.
- **A by-product is worth more than rounding.** The same search often finds that the rows contradict each other. No row may go for that reason, but it answers the request: there is no result. In the
  set with coefficients up to 2 this settles 178 of the 448 requests that no order ends (section 4).

No rule, table, solver or default is changed here.

## 1. The certificate

For a row `r` and the rows `s₁ … sₙ` that stay, it has a positive multiplier `m` for `r` and one multiplier `lᵢ` for each `sᵢ`. All are natural numbers. The check compares `m · r` with `Σ lᵢ · sᵢ`:

| Part | Condition | Why |
| --- | --- | --- |
| Each coefficient | that of `m · r` is at most that of the sum | the difference is the multiplier of the natural lower bound `0 ≤ x` |
| Constant, exact | that of `m · r` is at most that of the sum | then `m · r ≤ 0` |
| Constant, with rounding | that of `m · r` is less than that of the sum plus `m` | then `m · r < m`, so `r < 1`, and `r` is a whole number |

**Choices in the design:**

| Question | Chosen | Instead of | Reason |
| --- | --- | --- | --- |
| How are multipliers below 0 kept out? | natural numbers in the type | a check | a turned inequality can't be written down |
| How are circular deletions kept out? | a sequence, each checked against the rows still there | a list of the rows that may be cited | no second condition to check, and rows that went can be cited by none |
| What does a wrong certificate do? | it and those after it have no effect | an error for the run | a heuristic can't make a result wrong, only smaller. `refused?` gives the reason for reports |
| The multiplier 0 for the row | refused | allowed if the others contradict each other | that is another claim, with its own check (`contradicts`) |

## 2. What is proved

| Statement | Theorem |
| --- | --- |
| An accepted certificate: what satisfies the rows that stay satisfies the row | `why?_sound` |
| An exact one is accepted with rounding too | `why?_rounding` |
| **The deletions keep all natural solutions**, whatever the certificates are | `thin_iff` |
| What is left are some of the original rows, unchanged and in order | `thin_sublist` |
| Cleared denominators: the row's multiplier is positive, and the proportions stay | `clear_spec` |
| The last rows hold for some visible numbers exactly when hidden numbers complete them, for the original rows | `run_iff` |
| The hidden numbers that are put back are those of step M35, where both end | `run_lift_same` |
| Where step M35's driver ends, this one ends, with no more rows after any link | `run_of_run` |
| If the others add up to a contradiction, nothing satisfies the rows | `contradicts_sound` |

## 3. The 45 difficult requests

All orders of all unknowns but the first, with a limit of 200 rows. `scripts/m54/PROTOCOL.md` was fixed before the run.

| | `pointwise` | One row or none, with certificates | Several, exact | Several, with rounding |
| --- | --- | --- | --- | --- |
| Requests with an order that ends | 5 | 5 | **9** | **11** |
| Orders that end, of 270 | 21 | 21 | 27 | 29 |
| Refused for a coefficient | 249 | 249 | 243 | 241 |

- **The gain of exact certificates:** 6 orders of 4 requests. These are two systems, `A:3044` and `C:2521`, each with several requested values. The first needs only a multiple of one other row (`difficult_ends`).
- **The gain that needs rounding:** 2 orders of 2 requests, with one system, `A:11524`.
- No order is lost here. In the 21 orders that end with every way, the numbers of rows are the same.
- Step M42's Python also ends 27 orders with implications over the rational numbers. The certificates reach the same here.
- Of step M25's 13 other requests, which have bounds, none ends in any way.
- **34 of the 45 stay refused**, all for a coefficient other than 1, 0 and -1 that no deletion takes away.

## 4. Other systems

The first 500 requests of each set, all orders:

| Orders that end | All | `pointwise` | Exact | With rounding | Only with rounding, or only without |
| --- | --- | --- | --- | --- | --- |
| Fresh, coefficients up to 2 | 5,462 | 50 | 143 | 144 | 1, 0 |
| Coefficients up to 1 | 5,510 | 2,826 | 3,353 | 3,374 | 38, 17 |
| Sparse | 25,206 | 17,421 | 20,253 | 20,301 | 109, 61 |

- **More deletions can lose an order.** Exact certificates lost 6 orders that `pointwise` ends, all in the sparse set. A row that goes might later have covered another one (`lost_stops`). With rounding that
  is more frequent, as the last column shows.
- **Rows:** in the orders that end with every way, the most rows left fall from 12 to 10 in the sparse set and from 8 to 6 with coefficients up to 1. The medians change by one at most.

**Contradictions.** The search for a certificate sometimes ends with the multiplier 0 for the row. Then the rows that stay have no solution, and neither has the request, since every link is exact.

| | Requests with a contradiction | No order ends, with exact certificates | Of these settled by the contradiction |
| --- | --- | --- | --- |
| The 45 and the 13 | 0 | 36 and 13 | 0 |
| Fresh | 197 | 448 | **178** |
| Coefficients up to 1 | 254 | 39 | 23 |
| Sparse | 321 | 17 | 5 |

In every such request where an order does end, its last rows allow no value.

**The multipliers** are mostly small, but the search doesn't look for small ones. The largest is 22,871,685, and in the 45 requests it is 99,693. Two to four other rows are usual, seven the most.

## 5. Controls

| Control | Result | Test |
| --- | --- | --- |
| Transitivity: `x ≤ y`, `y ≤ z`, `x ≤ z` | the third goes. `pointwise` keeps it | `transitivity` |
| The natural lower bound: `x ≤ y` and `x ≤ y + z` | the second goes | `lower_bound` |
| The multiplier 0 for the row | refused, also beside a contradiction | `zero_multiplier` |
| Reversed sign: `z ≤ x` | refused at the coefficient, and it doesn't follow | `reversed_sign` |
| **Two rows that cite each other** | each certificate is right for the original rows, but the second is refused after the first. Without both, 4 would be a solution of `x ≤ 3` | `each_other` |
| Six rows for `x = y = z` | three go, and three stay | `circle` |
| Fractions 1/2 and 1/3 | the multipliers 6, 3 and 2 | `denominators` |
| `x ≤ 0` from `2x ≤ 1` | with rounding only. No exact certificate exists | `rounding`, `rounding_needed` |
| A wrong multiplier in a run | the row stays, and the driver stops as with `pointwise` | `wrong_certificate` |

**The first failure boundary** is two roundings. `x ≤ z` follows from `2x ≤ 2y + 1` and `2y ≤ 2z + 1`, but no certificate shows it, with rounding or without (`two_roundings`, proved for all multipliers). Each of the
two rows has to be rounded first, and that is what the division of step M52 does.

## 6. Recommendation

- **P1. Look for a contradiction before the first elimination.** `contradicts` with multipliers from the same search. It settles many requests without any order, and the check is one sum.
- **P2. Use the division of step M52 first, and exact certificates only for what is still refused.** On the 45 requests the division ends as many requests and more orders (37 to 41 against 27 to 29), and it needs no search. My Python trial of both together ended an order for 15 of
  the 45, or 17 with rounding. That trial isn't part of this replay, and nothing about the two together is proved here.
- **P3. Leave rounding out for now.** It ends 2 of the 45 requests more, both with the same system, and an exact certificate already covers most cases. The check exists if a later need shows up.
- **P4. Try `pointwise` too when an order is lost.** More deletions aren't always better.

These are for the next design round. Nothing is adopted.

## 7. Checks, trusted inputs, and what is open

**Commands:** `lake build Cleap.Bridge.M54Tests`; `scripts/m54/run.sh DIR` (four minutes after `lake build`).

**Checks of the replay:** Python computes each of the 145,760 replies again with its own code, and all agree. So do 18,416 answers of the certificate check: certificates that are right, changed ones, and those with the
multiplier 0. Each of the 139 accepted ones also holds for all points with numbers from 0 to 3 that satisfy the other rows.

**Run locally**, all with exit code 0, on Lean 4.36.0, with main MAINHEAD merged: `lake build --wfail`, `lake test`, `lake exe coverage`, `lake exe inventory`, the seven `scripts/check-*.sh`, and `mypy --strict` on the new
script. Left to CI: `scripts/test-checks.sh`. The replay ran before the merge.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M54Tests`. No hole, choice or audit exception.

**Trusted:** Lean's kernel, for every theorem and every example of `M54Tests`. **Not trusted:** the search. **Finite checks, not proofs:** sections 3 and 4, on generated systems. They say nothing of real queries.

**Not proved:** that the search finds every exact certificate that exists. That `pointwise`'s deletions all have certificates is checked in the replay and not proved.

**Open:** the time of the search and of the check, and a search for small multipliers.
