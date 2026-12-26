# Report: step M79 (does the search after the prefix repeat its work?)

26 December 2026 · brief: `doc/TASK-LEAN-AFTER-754.md`, M79 (PR 811) · base: main ebae4568, which has steps M49 and M62, Lean 4.36.0 · search: `Cleap/Bridge/M79Fresh.lean` · tests: `M79Tests.lean` · measurement: `scripts/m79` · trace: `doc/trace/M79.md`

**No complete point is ever tested twice, and leaving out the work that is repeated saves no time.** Step M62's fixed plan, 200 units in the boxes and then `dive`, should stay as it is.

- **The ceiling was known before.** A prefix has 200 units, and a simplex step of `dive` costs 15. If a whole prefix in vain were repeated work, 13 steps of about 2,000 could be saved.
- **Proved: a box never tests a point and refuses it** (`last_box`). Its limits for the last unknown are exact, so the first complete point that it reaches is a solution. An index of refused points would stay empty.
- **What is repeated are numbers for the first few unknowns.** Each box contains the one before it, and goes through them again. That is 4.1% of the units on the unseen requests, and 20% where there is an equation.
- **An exact exclusion of the cleared box works.** It is proved to give the same replies for no more units, and it finds 56 more points with 200 units (2,953 instead of 2,897).
- **It doesn't pay.** With equal work the whole search is 0.2% slower, and with equal time 0.0% quicker. The rule fixed before asked for 5%.

No rule, table, command or default is changed.

## 1. Which work can be repeated

| Place | Is a complete point tested there? | Can it repeat one that was refused? |
| --- | --- | --- |
| The boxes, with at least one unknown | only when it is a solution | no, proved (`last_row`, `last_box`) |
| The boxes, with no unknown | the one empty point, once for each side | yes, and it costs no unit (`no_unknowns`) |
| `dive`, before and after the boxes | a corner with whole numbers | no case. Such a corner satisfies the rows, and none of the numbers in the runs was refused by a guard. That is not proved here |
| The check on the term | the point that is handed over | it is tested once more on purpose, since the term decides |

So a skipped point and a skipped box are different things here. **A unit of a box pays for one number for one unknown.** Whole ranges of points are left out by the limits, and nobody tests them.
`2x = 2y + 1` shows it: the old boxes up to 3 go through all pairs with 4 units, and test none of them (`odd_ended`).

## 2. The exclusion

When the box up to `A` has been cleared, the next one only needs points with a number above `A`. `ring` goes through these, in the same dictionary order:

1. First the numbers up to `A` for the first unknown. A later number must be above `A`. This adds a known amount to each row, and so narrows the limits.
2. Then the numbers above `A`, where the old box takes over.

**The index is one number**, `A`, which the search has anyway. So nothing is built or stored. The cost is a second pass through the rows at each step where all numbers so far are up to `A`.

| Design choice | Instead of | Why |
| --- | --- | --- |
| Exclude the cleared box | a list of the points tested | there are no refused points to list |
| Narrower limits for the first unknown | leave out all its numbers up to `A` | that loses solutions such as `[0, 4]` (`first_unknown_only`) |
| The dictionary order as it is | the new part of the box in the cheapest order | the first solution would change |
| One pass over the rows (`span`) | a narrower copy of each row | the copies made the boxes 29% slower on the training sets, and this 13% |

| Theorem | Says |
| --- | --- |
| `ring_kept`, `sweepNew_kept` | if the smaller box is cleared: where the old search ends within its units, the new one ends with the same reply and at least as many units left |
| `ring_says`, `sweepNew_says` | with any number of units, a point is the first solution of the **whole** box, and "empty" is about the whole box |
| `boxesNew_same`, `boxesNew_less` | the same for the search as a client calls it: no answer changes, and never more units |
| `followNew_first`, `followNew_cost` | in step M62's plans: what the old prefix finds, the new one finds, and one budget covers everything |
| `followNew_sound`, `followNew_excl` | the numbers are checked on the original term, and a request without a result is never answered |

**The hypothesis is needed.** If the smaller box wasn't cleared, the ring can pass over the first solution and give a later one (`not_cleared`).

**Not proved:** that the whole plan never loses an answer. After a prefix in vain `dive` has at least as much of the budget as before, but nobody has proved that `dive` keeps an answer when it has more. No loss was seen with equal work.

## 3. Small cases

| Case | Result (`M79Tests`) |
| --- | --- |
| `near`, repeated numbers | 30 units in the old boxes, 28 in the new ones, the same point (`repeated`) |
| The same with 27, 28, 29 and 30 units | the new boxes find it from 28 on, the old ones from 30 on (`cut`, `cut_plan`) |
| A solution just above the cleared box, and one at the last number of the new box | both found (`edges`) |
| No solution | both searches end, and "open" is all that is said (`inconsistent`) |

## 4. Repeated units

| Requests | Open | Units with 200 | Repeated | Points tested | Refused |
| --- | ---: | ---: | ---: | ---: | ---: |
| Step M49's sets | 3,906 | 250,323 | 8.7% | 2,981 | 0 |
| Step M62's sets | 4,828 | 483,950 | 3.2% | 2,780 | 0 |
| All unseen sets | 4,738 | 451,048 | 4.1% | 2,897 | 0 |
| of these `equal`, with one equation | 525 | 27,716 | 20.5% | 457 | 0 |
| of these `remote`, constants up to 5,000 | 657 | 91,556 | 0.4% | 223 | 0 |

With 2,000 units the share is about the same, 3.6% on the unseen sets. Not every repeated unit can be saved: a number up to `A` must be looked at again if a later unknown can be above `A`.

## 5. Equal work and equal time

`scripts/m79/PROTOCOL.md` was written before an unseen request was drawn. On the training sets 164 units in the new boxes take as long as 200 in the old ones. The 4,738 unseen requests:

| Way | Results | From the boxes | Units | Steps of `dive` | Time |
| --- | ---: | ---: | ---: | ---: | ---: |
| old, 200 units, then `dive` | 4,662 | 2,897 | 451,048 | 240,417 | 1,746.6 ms |
| **equal work**: new, 200 | 4,663 | 2,953 | 437,568 | 234,871 | 1,749.7 ms (+0.2%) |
| **equal time**: new, 164 | 4,662 | 2,899 | 372,404 | 240,286 | 1,746.4 ms (0.0%) |
| old, 2,000 | 4,680 | 3,527 | 2,959,304 | 169,145 | 2,128.1 ms |
| new, 2,000 | 4,681 | 3,562 | 2,864,700 | 164,139 | 2,215.0 ms (+4.1%) |
| `dive` first, then the old boxes | 4,685 | 43 | 826,328 | 395,396 | 2,548.3 ms |
| `dive` first, then the new boxes | 4,685 | 43 | 736,837 | 395,396 | 2,541.8 ms (-0.3%) |
| old boxes alone, 200 | 2,897 | 2,897 | 451,048 | 0 | 214.7 ms |
| new boxes alone, 200 | 2,953 | 2,953 | 437,568 | 0 | 242.6 ms (+13.0%) |
| new boxes alone, 164 | 2,899 | 2,899 | 372,404 | 0 | 214.5 ms (-0.1%) |

- **Equal work:** one result gained (`L:506`), none lost, and other numbers for 30 requests, all of them checked. 3% of the units are saved, and each unit takes 16% longer.
- **Equal time:** the boxes alone gain 32 points and lose 30. In the plan `dive` finds those, so the results are the same, with other numbers for 43 requests.
- **The tail:** 99% of the requests take at most 6.7 ms with the old boxes and 6.5 ms with the new ones. The largest loss for one request is 1.1 ms, the largest gain 4.6 ms.
- **Requests that no way answers**, 52 of them, take 371 ms with both.
- **By set** with equal work: from 6.3% quicker (`large`, coefficients up to 25) to 5.1% slower (`edge`, only 25 requests). On `equal` 2,000 units are 21.5% quicker with the new boxes, 12 ms on 525 requests. Such gains come from few requests that `dive` finds hard, and the training sets don't show them as a rule that could be fixed beforehand.
- **The rule isn't met.** On the training sets with equal work, step M49's requests are 2.8% quicker and step M62's 1.5% slower.

## 6. What this suggests

- **P1. Keep step M62's plan with the old boxes.** The new ones are correct, and not worth their code.
- **P2. Don't look for a cache of tested points.** For these searches it would be empty.
- **P3. If the boxes themselves should become quicker, their limits are the place**: each unit goes through all rows at least twice. That needs no exclusion.

All systems are generated. Nothing here says how the requests of users look.

## 7. Checks, trusted inputs, and what is open

**Commands:** `scripts/m79/run.sh DIR` (about 5 minutes, after `lake build`). `scripts/m79/recorded.txt` is the output behind this report.

| What | By |
| --- | --- |
| Each point | the term, and `summary.py` again without Lean |
| The same numbers for no more units, wherever the old boxes find some | the theorems, and `summary.py` for three plans |
| The count of repeated units | a copy of the box in `Measure.lean` that keeps a set of what it met. It stops the run if its units differ from the search's |

**Timing:** one container with 4 cores and nothing else running, compiled Lean, five runs of each way, every second one in the reverse order, the median for each request.

**Run locally**, all with exit code 0, on Lean 4.36.0, on the base ebae4568: `lake build --wfail` (2,467 jobs); `lake test`; `lake exe coverage`; `lake exe inventory`; `scripts/check-owner-imports.sh`, `check-source-deps.sh`, `check-forbidden.sh`, `check-guard-order.sh`, `check-classical.sh`, `check-compat.sh`, `check-trace.sh`; `value_readers.py`; `import-bounds.py`; `gen-e3-company.py --check`; `mypy --strict` on the scripts. **Left to CI:** `scripts/test-checks.sh a`, `b` and `c`.

**Compiler settings:** the package's own, with `backward.match.sparseCases = false`, also in `scripts/m79/lakefile.toml`.

**Axioms:** `propext` and `Quot.sound` at most, pinned in `M79Tests`. No hole, choice, native proof or audit exception.

**Trusted:** Lean's kernel. For the compiled runs also the compiler, and `summary.py` checks the points by other code.

**Open:** a proof that a whole corner of `dive` always satisfies the rows, and that more budget never costs `dive` an answer.
