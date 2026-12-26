# Report: step M43 (an order of elimination, found by looking ahead)

25 December 2026 · brief: `doc/TASK-LEAN-AFTER-625.md`, M43 · base: main c353322, Lean 4.36.0 · experiment: `Cleap/Bridge/M43Order.lean` · tests: `M43Tests.lean` · measurement: `scripts/m43` · trace: `doc/trace/M43.md`

**A small search finds an order for step M35 wherever there is one, within its limits. On the 45 difficult requests that adds nothing: the four that can be done at all are already done by the order in which the unknowns are written.**

- **What is found is step M35's own result**, so its theorems apply. The choice of the order needs no trust (`find_agree`).
- **When a full search finds nothing, every order is refused** (`find_exhausted`). If no unknown was refused for the number of rows, a higher limit doesn't help either. It never means that there is no solution.
- **It helps where the coefficients are ones.** In the set `unit` 1,261 of 2,000 requests come to an end, against 781 in the written order. In `sparse` it is 1,250 against 653.
- **Taking the unknown that leaves the fewest rows** gives the best order in nearly all cases. Greedy with this rule finds 1,045 and 965 of them. The rest needs going back.

**Recommendation:** where step M35 is used, use the full search with `fewest`, and a limit on links from about 8 unknowns on. For the 45 requests, coefficients above one are the obstacle, and step M44 is about those. No rule, table, finder or default is changed by this step.

## 1. The search

Before each link every hidden unknown is tried on the rows of that moment (`look`). There are three replies for each: it can go, it has a coefficient that step M29 doesn't support, or it would leave too many rows.

- **The policy** says which of those that can go comes first: as they were given (`inOrder`), or the one that leaves the fewest rows (`fewest`). By its type a policy can only sort.
- **The reach** says how much is tried: only the first one (`one`, greedy), or after a dead end the next one too (`all`).
- **Unknowns are named by their original places.** The link has another number, the place at that moment, and step M35 works that out.

| Answer | Means |
| --- | --- |
| `chain` | an order of the hidden unknowns, with step M35's result for it |
| `exhausted` | all within the reach was tried, with the numbers of refusals for a coefficient and for rows |
| `links` | the limit on links was reached |
| `places` | a hidden unknown isn't there, or is named twice |

## 2. What is proved

| Theorem | Says |
| --- | --- |
| `search_order` | an order that is found is a permutation of the hidden unknowns, and step M35's driver comes to the end with it |
| `find_exhausted`, `search_dead` | after a full search without a result, step M35 refuses every permutation within the limit on rows. With no refusal for rows, it does so with any limit |
| `find_iff` | the last rows hold at `y` exactly when `y` is the visible part of a solution |
| `find_agree` | two orders, by whatever policy and limit, leave the same relation |
| `find_solution` | the hidden numbers that are put back make a solution of the original rows, with the same visible part |
| `find_values` | for a term whose result is the first unknown: its values, from the last rows |

**Why other hidden numbers are acceptable.** Two orders can put back different numbers: (3, 3, 0) and (3, 0, 3) for the visible 3 in `other_witness`. All that is claimed for them is that they satisfy the original rows, and `find_solution` proves this for every order. `find_iff` and `find_values` speak of the visible part, and don't mention hidden numbers. A client that needs one particular solution, such as the least, can't take it from here. For several unknowns there is no least one in general.

## 3. Examples and controls

| Case | Result | In `M43Tests` |
| --- | --- | --- |
| **An order that makes a two**: `s ≤ t`, `t + s ≤ a`, `1 ≤ s` | both greedy policies take `t` first and fail; the full search goes back and finds `s`, `t` | `goes_back` |
| A two that goes away | found without going back | `looks_again` |
| Three hidden unknowns, given in two orders | original places in the order, other places in the links | `names_kept` |
| A place that isn't there, or twice | refused | `wrong_places` |
| Rows: 12 needed | refused at 11, with the rows as the reason, and found at 12 | `row_limit` |
| Links: 3 needed | stopped at 2, which is no dead end | `link_limit` |
| `2t ≤ s`, `s ≤ t + a`, `s ≤ 2t + 1` | no order with any limit, proved; and all zeros are a solution | `never_found`, `never_solvable` |
| The same reply for greedy says less | there is an order | `greedy_isnt_all` |
| Back to a term | 2 is a value and 1 isn't | `term_values` |

**The rule `fewest` can mislead.** In the first example `t` leaves 3 rows and `s` leaves 4, and `t` is the wrong one.

## 4. The measurement

`scripts/m43/run.sh` takes out all unknowns but the first, with at most 200 rows and 400 links. No row is left out for saying nothing new. The first five sets are step M35's, and there every permutation is run too. The sixth has 8 or 9 unknowns. Seeds, shapes and limits were fixed before the first complete run.

**Requests that come to an end:**

| Set | Requests | Written order | Greedy, `inOrder` | Greedy, `fewest` | Full search | Some permutation |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| The 45 without a bound | 45 | 4 | 4 | 4 | 4 | 4 |
| The 13 with a bound | 13 | 0 | 0 | 0 | 0 | 0 |
| Fresh, coefficients up to 2 | 2,000 | 9 | 22 | 23 | 23 | 23 |
| Unit, coefficients up to 1 | 2,000 | 781 | 813 | 1,045 | 1,261 | 1,261 |
| Sparse, two or three ones | 2,000 | 653 | 690 | 965 | 1,250 | 1,250 |
| Differences | 1,000 | 1,000 | 1,000 | 1,000 | 1,000 | 1,000 |
| Large, 8 or 9 unknowns | 100 | 16 | 20 | 37 | 55 with `inOrder`, 64 with `fewest` | not run |

- **None is added on the 45.** The other 41 have no order at all. No unknown was refused there for its rows, so by `find_exhausted` no limit helps.
- In the large set the full search with `fewest` stopped at the limit on links in the other 36 requests. Whether these have an order is open.

**The largest number of rows after a link**, in the full search, for the requests that end with both policies:

| Set | `inOrder`: median, 99%, most | `fewest`: median, 99%, most | `fewest` has the best permutation |
| --- | --- | --- | --- |
| The 45 (4 of them) | 3.5, 6, 6 | 3.5, 4, 4 | 4 of 4 |
| Unit | 5, 33, 85 | 4, 28, 85 | 1,253 of 1,261 |
| Sparse | 8, 75, 195 | 6, 65, 195 | 1,237 of 1,250 |
| Differences | 8, 35, 75 | 6, 24, 36 | 980 of 1,000 |

The largest numbers, 85 and 195, are in requests that have only one order that ends. So the order alone doesn't keep the lists short.

**Links.** The full search with `fewest` tried 21 or fewer in 99% of the sparse requests that have an order, and at most 53. To find that there is none took 15 in the middle and 142 at most.

**Checks of the runs.** A separate Python program does each search again: the order, the reason, the counts, the links, the last rows and the point. All 28,580 replies agree. In the first five sets the full search ends exactly where some permutation does, and all permutations that end allow the same values. Every point satisfies the original guards.

This is a finite computation on generated systems. It says nothing of real queries, and no times were measured.

## 5. What this suggests

- **P1. Join this with a step for larger coefficients.** With M44's scaling an unknown could also go where only rows are left. The search stays the same, and `look` gets one more way to say yes. This is what the 41 requests need.
- **P2. Remember what was tried.** Different orders of the same unknowns often lead to the same rows. The search for the large set would gain most, but two lists that only say the same would have to be recognised.

## 6. Checks, trusted inputs, and what is open

**Commands:** `lake build Cleap.Bridge.M43Tests`; `scripts/m43/run.sh DIR` (under a minute after `lake build`).

**Run locally**, all with exit code 0, on Lean 4.36.0 and main c353322 with this step: `lake build --wfail` (2,252 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, `import-bounds.py`, `gen-e3-company.py --check`. `mypy --strict` finds nothing in the new script; it does in older scripts that it imports. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, through Lake, with `backward.match.sparseCases = false`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M43Tests`. No hole, choice or audit exception.

**Trusted:** Lean's kernel, for every theorem and every example of `M43Tests`. **Finite checks, not proofs:** section 4, where the search runs as compiled code.

**Open:** that `fewest` is nearly always best is measured, not proved, and it isn't always so.
