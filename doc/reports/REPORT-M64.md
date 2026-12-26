# Report: step M64 (an order for several hidden unknowns, with rows cleaned between the links)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-692.md`, M64 · base: main b2cd9800, with M52 (PR 723) and M53 (PR 710), Lean 4.36.0 · experiment: `Cleap/Bridge/M64Order.lean` · tests: `M64Tests.lean` · measurement: `scripts/m64` · trace: `doc/trace/M64.md`

**An order is now searched for, and the rows can be cleaned before each link. Whatever is chosen, the answer is exact.** Which cleaning is used matters much more than which score chooses the order.

- **Of the 45 difficult requests 39 are complete, and of the 33 mixed ones 28.** That is every one that has an order at all with these links, and the plain written order completes 28 and 20.
- **To divide the rows never gains an order.** This is proved (`divide_same`). It only makes the numbers smaller. **To leave out rows that others cover does gain orders:** in the made systems with four or five hidden unknowns 413 of 500 requests are complete, against 219.
- **The written order with a way back is the cheapest search.** The scores need up to 1.7 times as many links on the difficult requests and in return keep the numbers a little smaller.

**Recommendation:** use step M52's `around` before each link, and try the unknowns as they are written, coming back after a dead end. Nothing is adopted by this step.

## 1. What is proved

A `Path` is a sequence of step M53's outcomes, each for cleaned rows. Cleaning is one of step M52's `Cleaner`s, which bring their proofs. So a path that isn't exact can't be written down.

| Theorem | Says |
| --- | --- |
| `path_iff` | **for every end, order and cleaner**: what is left holds at `y` exactly when `y` is the visible part of a solution of the original rows |
| `path_solution` | the hidden numbers, put back, make a solution, and the visible ones stay as they are |
| `path_same`, `run_same`, `find_same` | two paths leave the same relation **if they keep the same unknowns** |
| `run_kept`, `find_all` | what is kept at a complete end, in original places |
| `none_lost` | no cleaner loses an order that completes without it |
| `divide_same` | with the division alone exactly the same orders complete as without it |
| `as_is_same` | without a cleaner the orders that complete are step M53's |
| `search_all`, `find_all` | an order that is found comes to the end |
| `search_dead`, `find_dead` | after a full search without a result no order does, for this cleaner and limit |
| `derives_iff_visible` | the values of a term, from what is left |

**Why a division gains nothing.** Step M53 can go on when, for each pair of bounds, the coefficient of the unknown in one of them divides that whole row. That stays true or false when a row is multiplied or divided. Step M52 gains orders by dividing, since step M35 needs the coefficient 1. Step M53 doesn't need it.

`none_lost` compares with no cleaner. Between two cleaners an order can be lost (section 2).

## 2. Examples and controls

| Example | Result | Theorem |
| --- | --- | --- |
| Step M53's `five` | the six last rows become one, `5 ≤ a`; every value from 5 on, proved for the term from the order that was found | `five_out`, `five_values` |
| The condition on remainders in the other order | it comes back, and `s` is still there | `five_stops` |
| **A cheaper first step that leads nowhere** | without `t` 3 rows and 18 digits are left, without `s` 4 rows and 33 digits. But only `s` first completes. Both scores choose wrong, and the written order is right | `cheap_first`, `cheap_wrong` |
| The same with cleaned rows | three hidden unknowns; a search that comes back finds the order after 9 links, the written order after 3 | `cheaper_wrong` |
| An order gained | `0 ≤ a + 2s` says nothing, but it blocks `s`. To leave it out helps, to divide it doesn't | `idle_gained` |
| **An order lost** | `3s + 1 ≤ 0` covers `3s ≤ a + 3`. Divided it doesn't any more, and no order is left | `spoiled_lost`, `spoiled_dead` |
| **Different unknowns are out** | both relations are about two numbers and differ at (0, 0). They aren't comparable | `other_unknowns` |
| Too few links, wrong places, the limit on rows | each has its own reply, and none is an exclusion | `few_links`, `places`, `limited` |
| The links that a score computes at once | `ranked` asks for a proof that they are allowed, so a search checks its allowance before it computes them | `ranked`, `Policy.atOnce`; found in review: the first version checked afterwards, with the same replies and counts |

## 3. Every order

`scripts/m64/PROTOCOL.md` was written before the run. A trial in Python came before it, on three of the four sets, and is described there. The limit is 200 rows.

| Requests with an order that completes | All | As they are | Divided | Compared | `around` |
| --- | --- | --- | --- | --- | --- |
| **Difficult, without a bound** | 45 | 39 | 39 | 39 | 39 |
| … of these mixed | 33 | 28 | 28 | 28 | 28 |
| … in the written order | 45 | 28 | 28 | 30 | 30 |
| … mixed, in the written order | 33 | 20 | 20 | 22 | 22 |
| Coefficients up to 3 | 2,000 | 1,166 | 1,166 | 1,543 | 1,555 |
| Coefficients up to 9 | 2,000 | 611 | 611 | 974 | 1,007 |
| Four or five hidden unknowns | 500 | 219 | 219 | 412 | 413 |

"Compared" leaves rows out by step M42's `pointwise`. `around` compares, divides and compares again.

- **Single orders:** 156 of the 270 for the 45 complete with a comparison, and 144 without.
- **Lost orders:** `around` misses 4, 2 and 177 orders of the made sets that `compared` completes, and gains 32, 59 and 363. In 2, 2 and 5 requests no order is left after the loss. None of the 45 loses one.

**The peak**, the most binary digits of a coefficient or constant in the orders that all four complete:

| Median, 95%, most | As they are | Divided | Compared | `around` |
| --- | --- | --- | --- | --- |
| The 45 | 5, 11, 13 | 5, 9, 12 | 5, 10, 12 | 5, 9, 10 |
| Up to 3 | 5, 12, 43 | 4, 8, 31 | 4, 9, 31 | 3, 6, 19 |
| Up to 9 | 6, 21, 59 | 6, 13, 28 | 6, 15, 53 | 6, 11, 24 |
| Four or five hidden | 6, 14, 43 | 5, 9, 26 | 5, 9, 35 | 4, 7, 18 |

In the last set at most 143 rows are left at the end without a cleaner, and at most 3 with `around`.

## 4. The choice of the order

All with `around`. "One" takes the first unknown that can go and never comes back. "All" comes back after a dead end, so it completes whatever has an order. Links are counted, not time: each is one elimination that was computed, also in vain. The written order computes a link when its turn comes, and a score needs one for each hidden unknown first.

| | Written | Fewest rows | Fewest digits |
| --- | --- | --- | --- |
| **The 45**, one: complete, links | 39, 153 | 39, 261 | 39, 261 |
| … all: links | 161 | 264 | 264 |
| Up to 3, one: missed, links | 12, 4,502 | 3, 6,325 | 1, 6,326 |
| … all: links | 4,858 | 6,422 | 6,419 |
| Up to 9, one: missed, links | 2, 4,535 | 0, 5,600 | 0, 5,600 |
| … all: links | 4,845 | 5,673 | 5,673 |
| Four or five hidden, one: missed, links | 14, 2,762 | 7, 6,071 | 4, 6,070 |
| … all: links | 4,936 | 7,757 | 7,756 |
| … all: mean peak, most | 4.6, 16 | 4.3, 9 | 4.2, 9 |

- **A score that never comes back misses fewer orders than the written order, but some.**
- **To come back costs little here** with cleaned rows. Without them the last set needs 10,060 links in the written order, about twice as many.
- **The scores differ little from each other.** Digits are a bit better than rows in the made sets. For the 45 they are a bit worse with `around` (212 digits in all against 204, and 207 in the written order).

**Checks of the runs.** Python computes each of the 188,900 paths and 109,080 choices again, and all agree with Lean. It tries each completed point on the original guards. Where there is none, a search through small hidden numbers finds none. Runs are compared only if they took out the same unknowns, and then they always agree. Links and the comparison of rows come from the scripts of steps M44 and M42, and the rest is written again.

These are finite computations on generated systems. They say nothing of real queries.

## 5. What this suggests

- **P1. Use `around` before each link**, and the written order with a way back. No claim changes.
- **P2. Use the score by digits only where numbers get large**, or where a search can't come back.
- **P3. Compare rows up to a positive factor.** Then a division couldn't spoil a comparison. By `divide_same` a division isn't needed for the orders at all.
- The six of the 45 that don't complete need a way on from a condition on remainders (steps M36, M45 and M61), not another order.

## 6. Checks, trusted inputs, and what is open

**Commands:** `lake build Cleap.Bridge.M64Tests`; `scripts/m64/run.sh DIR` (about a minute after `lake build`).

**Run locally**, all with exit code 0, on Lean 4.36.0: `lake build --wfail` (2,379 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`, `import-bounds.py`, `gen-e3-company.py --check`; `mypy --strict` on the new script. **Left to CI:** `scripts/test-checks.sh a`, `b`, `c` and `d`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M64Tests`. No hole, choice or audit exception.

**Trusted:** Lean's kernel, for every theorem and every example of `M64Tests`. **Finite checks, not proofs:** sections 3 and 4, where the program runs as compiled code.

**Open:** times. The cost of cleaning isn't in the count of links.
