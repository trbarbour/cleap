# Report: step CA13D (the affordable solution interval, without walking the list)

24 December 2026 · Claude for Timothy Barbour · Brief [CA13D](../TASK-AGDA-PARALLEL-502.md) · Review [payment threshold](../REVIEW-AGDA-DURING-502.md) · Trace [`doc/trace/CA13D.md`](../trace/CA13D.md) · Base `fc3044219e` · Sources [`agda/clients/CA13D/`](../../agda/clients/CA13D), [`agda/test/refused/CA13D/`](../../agda/test/refused/CA13D), [`agda/ca13d/`](../../agda/ca13d)

## 1. Answer

**The affordable solutions are one interval, and at most 45 operations find it, for any numbers.** Take x ≤ b, y ≤ c and x + qy = t, with a coin worth q ≥ 2. `affordable` returns `none`, or the first y, the last y and their count, at any fuel. It holds every affordable solution and nothing else (`sound`, `complete`), so every tie is in.

**The review's monotonicity argument is right for q ≥ 2 and false for q = 1.** `due-mono` proves the first. The review's counterexample is checked for the second: with b = 1, c = 2, t = 2 and fuel 2, the solution (1, 1) costs 3 and the next one, (0, 2), costs 2. A scan that stops at the first unaffordable solution loses the only affordable one.

**At q = 2 this is the generated query of CA11H.** `change-interval` says that its search returns exactly this interval, in this order, with status `exhausted` when b + c ≤ fuel and `cut` otherwise. It holds for every target, both bounds and every fuel, and on all four engines (`every-search`).

**The interval doesn't say that the search has ended.** `no-rule` proves that no function of the target, the two bounds and the interval gives the status. The fuel is missing there. A request that includes it does determine the status, by the test b + c ≤ fuel.

I also wrote CA12D (PR 511), which isn't on this base. Nothing of it is imported, copied or needed here. The two steps prove their overlap, two draws at q = 2, by different routes.

## 2. The price

A draw from b spends one unit for each number above 0 that it looks at, and 0 comes free after 1. So x costs b − x + [x > 0], where [ ] is 1 if the condition holds and otherwise 0. Written without subtraction, the price of a solution is

> price + t = b + c + (q − 1)y + [x > 0] + [y > 0].

This is derived from the draws (`drawn-to`, `drawn-from`, `request-to`, `request-from`): a pair is returned exactly when it is a solution and the right side is at most t + fuel.

One coin more adds q − 1. The term [x > 0] can fall by 1 once, where the ones run out, and [y > 0] can't fall. So for q ≥ 2 the price never falls. At q = 2 the last two solutions may cost the same, and at q = 1 the last can be cheaper.

## 3. The procedure

| Step | Definition | Proved |
| --- | --- | --- |
| Fewest coins | (t − b) / q rounded up; a difference that stops at 0 is the wanted value here | `feasible-to`, `feasible-low` |
| Most coins | the smaller of c and t / q | `feasible-to`, `feasible-high` |
| Reach | the smaller of that and (t + fuel − b − c) / (q − 1): what the budget allows for the coins' share alone | `within-reach` |
| End | the first affordable one of the reach, one below, and two below; otherwise `none` | `complete`: the two units [x > 0] and [y > 0] take at most two coins away |

**Subtraction.** If t + fuel < b + c, the difference in the reach stops at 0, and that value only proposes a candidate. Each candidate is tested before it is used. A difference is taken for a true one only with its bound at hand (`restores` has the premise). `solution` gives x = t − qy only for a feasible y.

**Cost.** `CA13D.Cost` is the same procedure with a counter, and `same` proves that. One operation is one +, −, ×, quotient, comparison or test for 0, whatever the size of the numbers. `cost` proves at most 45, and the comparison reaches 45. For numbers of n bits each operation has the usual cost of n-bit arithmetic. Listing the solutions costs their number in addition. No bisection is needed.

**The solutions without a budget.** `solutions` gives that interval for every q ≥ 1, and `covered` proves that a fuel of b + c returns all of it, at q = 1 too.

## 4. Why an exact count can't show that a search has ended

The count is about solutions, and a cut is about paths. A path that fails the test also spends fuel, and the search is cut when it can't finish such a path. The dearest path draws 0 twice and costs b + c. The dearest solution can cost less, or there may be no solution.

| t, b, c | Fuel | Search | Shown by |
| --- | --- | --- | --- |
| 4, 2, 1 | 2 | (2, 1), cut | `all-there-and-cut` |
| 4, 2, 1 | 3 | (2, 1), exhausted | the same span, and another status |
| 5, 2, 1 | 2 | nothing, cut | `none-and-cut` |
| 5, 2, 1 | 3 | nothing, exhausted | the same |

So the count 1, though exact and equal to the number of all solutions, goes with both. `ends-to` and `ends-from` give the only rule: b + c ≤ fuel.

## 5. Controls

| Case | Result | Shown by |
| --- | --- | --- |
| Impossible target, 241 from 120 ones and 60 twos | `none` at every fuel | `too-much` |
| Between two sums, 1 from twos only | `none` at every fuel | `between` |
| All bounds, target and fuel 0 | first 0, last 0, count 1 | `no-money` |
| One bound 0 | one solution each | `no-coins`, `no-ones` |
| 120 from 120 and 60, fuel 60 and 61 | `none`, then the first endpoint alone | `at-the-edges` |
| The same, fuel 90: a cut in the interior | 0 to 28, count 29 | `at-the-edges` |
| The same, fuel 120 and 121: a tie at the last endpoint | count 59, then 61 | `at-the-edges`, `last-two` |
| q = 5, where the last coin costs 3 and the others 4 | counts 0, 3, 4, 5 | `fives` |
| q = 1, t 2, b 1, c 2, fuel 2 | prices 3 and 2; no interval from the first solution on is right | `falls-at-one`, `one-lost`, `one-no-prefix` |

Each of the six refused files has an accepted twin before the refused line: a price that falls (`FallsAtOne`), a tie left out (`TieLeftOut`), a status taken from the count (`EndedByCount`), the theorem used at q = 1 (`ScanAtOne`), the reach taken for the end (`DivisionAlone`), and a difference below 0 taken for a solution (`PastTheTarget`).

## 6. The compiled comparison

`agda/ca13d/run.py` spends the budget unit by unit over both bounds, and uses neither a formula for the price nor the interval. The outputs are in [`recorded.txt`](../../agda/ca13d/recorded.txt).

| Compared with the enumeration | Requests |
| --- | --- |
| The span, and the outcome read from it: q from 2 to 6, bounds up to 6 at q = 2 and up to 4 above, every target up to one past the greatest, every fuel up to b + c + 1; and bounds 120 and 60 | 13,904 |
| The two draws of the model | 13,904 |
| The generated `change` of CA11H, q = 2 | 4,904 |
| Numbers of 20 to 40 digits, where the ends are tested for being ends | 90 |

All agree. At q = 2 with bounds up to 6 the enumeration also finds the review's own counts: of 4,900 requests, 925 are cut with every solution there and 385 are cut and have none. Four faulty accounts are each noticed: the end by division alone, one of two equal prices, the first rounded down, and the status from the count.

**No time was measured.** No timing slot was used, and nothing is claimed about speed. The operation counts are exact.

## 7. Trust and limits

| Module | Class | Generated program reached |
| --- | --- | --- |
| `Arithmetic`, `Draws`, `Threshold`, `General`, `Cost` | Verified core; the model for any q | None |
| `Tied`, `Controls` | Verified core | `change`, through CA11H |
| `Program` | Executable support, without `Agda.Builtin.Strict` | `change` |
| `ca13d/Main` | Outside both, since it does input and output | |

`agda/caf2/run.sh roots` gives its verdict, compatible core, for all eight modules under `clients`. The trace lists the builtins.

- **Machine-checked:** sections 2 to 5. **Observed at run time:** section 6. **Model assumption:** one operation of section 3 is the unit of cost.
- **Trusted:** Agda's checker, and for section 6 also its backend and GHC.
- **For q above 2 there is no generated query.** `general` is about the two draws of `CA13D.Draws`, and only `Tied` speaks of a program.
- **q = 1 has its solutions and no affordable span.** The affordable ones there needn't start at the first solution.
- **Two draws in this order.** Another order, a third coin or another fuel policy needs another price and another rule for the status.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca13d/run.py check'`, a little over a minute, most of it compiling. CI doesn't run it.
- `agda/caf2/run.sh roots $(cat agda/ca13d/roots.txt)`
- `agda/scripts/check.sh`, the whole pilot check. It finds the new group and its six refused files by itself.
- The smallest witness: `agda/clients/CA13D/Controls.agda`, `one-first` and `one-next` for q = 1, and `last-two` for the tie at q = 2.
- Versions: Agda 2.8.0.2 from `agda/toolchain.nix`, which is unchanged.

## 9. Decision

**Accept the interval as the direct answer to CA11H's payment query at any fuel.** A client that wants the answers, their number or the last one can ask for the span. A client that wants to know whether the search has ended has to compare b + c with the fuel, which is the only test for that. If `solutions` is `none`, that proves that there is no solution at any fuel, and nothing about the search: for target 5 with bounds 2 and 1, the search at fuel 2 is still cut. Return the status and the evidence about solutions separately.

Don't stop a scan at the first unaffordable solution for a coin worth 1. No decision of Tim's is needed for this step to land.
