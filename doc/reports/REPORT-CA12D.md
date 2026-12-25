# Report: step CA12D (the bounded payment relation, solved directly)

24 December 2026 · Claude for Timothy Barbour · Brief [CA12D](../TASK-AGDA-AFTER-488.md#ca12d) · Review [change query](../REVIEW-AGDA-THROUGH-488.md#independent-check-of-the-change-query) · Trace [`doc/trace/CA12D.md`](../trace/CA12D.md) · Base `358a91a1` · Sources [`agda/clients/CA12D/`](../../agda/clients/CA12D), [`agda/test/refused/CA12D/`](../../agda/test/refused/CA12D), [`agda/ca12d/`](../../agda/ca12d)

## 1. Answer

**The direct solver and the two bounded draws give the same outcome, for every target, both bounds and every fuel.** The relation is x ≤ b, y ≤ c and x + 2y = t. "The same outcome" means the same list in the same order, and the same status. The review compared the two accounts on 54,418 cases. This is now a theorem in Agda, `same-outcome`.

**The solver tries nothing in vain.** It works out the least and the greatest y, and lists one payment for each y between them. For t = b = 120 and c = 60 that is 61 payments, where the reference tests 7,381 pairs.

**A refutation and an exhausted search stay two different results.** For target 241 the solver proves at once that there is no payment. The reference is cut at every fuel below 180, and it is proved that no engine can report `exhausted` on each refutation and still equal the reference.

The theorem is about CA10F's walk with a local test. **It says nothing of a generated program.** That link is a later review. No payment implementation or fixture was read or imported, and no shared file changed.

## 2. The two interfaces

| | `solve t b c` | `replay t b c fuel` |
| --- | --- | --- |
| Question | Which payments are there? | What does the search return at this fuel? |
| Result | `solutions` with all of them, or `impossible` with a refutation. There is no third case | A list and a status, `exhausted` or `cut` |
| Fuel | Not mentioned in its module | Filters the list by price, and decides the status |
| Theorem | `interval≅`: one position for each solution, none for anything else | `same-outcome`: equal to `reference` |

`Solution` in `Interval` is the whole specification. The solver's module imports no walk and no search tree.

## 3. The solver

| Step | Definition | Proved |
| --- | --- | --- |
| Least y | half of t − b, rounded up; 0 when t ≤ b | `lowest-least`, `lowest-covers`: lowest ≤ y exactly when t ≤ b + 2y |
| Greatest y | the smaller of c and half of t | `highest-greatest`, `highest-fits` |
| Feasible? | lowest ≤ highest, asked before the length is computed or a payment is built | `unguarded`: the test only saves work |
| Payments | (t − 2y, y) for ascending y | `interval≅`; 2y ≤ t holds for each y listed |

The one subtraction made before the test is t − b. There a difference that stops at 0 is the wanted value, max(0, t − b), and `minus-least` and `minus-bounds` need no premise.

## 4. Fuel

**Price.** The price of a solution is b + c − t + y + [x > 0] + [y > 0], as in the review. The filter compares b + c + y + [x > 0] + [y > 0] with t + fuel, so it subtracts nothing. `price-law` shows that for a solution the difference is a true one. `returned≅` states what the reference returns without mentioning a search: v has a position exactly when it is a solution with a price within the fuel, and then it has one.

**Status.** `reference-status` is proved by itself, without the list: exhausted exactly when b + c ≤ fuel, at zero bounds too. The longest path draws 0 twice.

**Order.** The walk takes the greatest x first, so y ascends. The proof goes by induction on b: one more allowed coin of one unit puts at most one payment in front of the interval (`one-more`, `unchanged`).

| t | b | c | Fuel | Reference | Reason |
| --- | --- | --- | --- | --- | --- |
| 120 | 120 | 60 | 90 | 29 payments, cut | `at-90` |
| 120 | 120 | 60 | 120 | 59, cut | (2, 59) and (0, 60) both cost 121 |
| 120 | 120 | 60 | 121 | all 61, still cut | `at-121` |
| 120 | 120 | 60 | 180 | all 61, exhausted | `at-180` |
| 241 | 120 | 60 | below 180 | none, cut | `at-241`, for each such fuel |
| 241 | 120 | 60 | 180 | none, exhausted | `at-241-late` |

**Why an early refutation can't replace the cut.** `refuted-is-cut`: with no solution and fuel < b + c, the reference is `outcome [] cut`. `no-shortcut` takes any engine that reports `exhausted` whenever there is a refutation, and derives a contradiction from its agreement with the reference. A client that wants the stronger fact has to ask `solve` for it.

## 5. Controls

| Case | Shown by |
| --- | --- |
| Nothing to pay, also with no coins and no fuel | `nothing-to-pay` |
| One bound is zero | `zero-bounds` |
| Parity gap: 5 from coins of two units only | `parity-gap` |
| Too few coins, without a parity gap | `too-few-coins` |
| Overpayment: a test by truncated difference accepts 4 for 3 | `overpaid`; refused `Overpayment` |
| A price without its last two terms is too low | `flat-is-too-low`; refused `ZeroBoundPrice` |
| The greatest price isn't the fuel that finishes the search | `early`; refused `LastPriceIsNotNeed` |
| The same payments in the other order | refused `OtherOrder` |
| A refutation taken for an exhausted search, and the lemma for a cut used at 180 | refused `RefutedIsNotFinished`, `RefutationNeedsFuel` |

Each refused file has an accepted twin before the refused line.

## 6. The compiled comparison

`agda/ca12d/run.py` has its own account in Python, which draws and tests, and knows neither the interval nor the price. The compiled reference, replay and solver printed exactly its lists, order and status on 4,905 queries: b and c from 0 to 6, t from 0 to b + 2c + 1, fuel from 0 to b + c + 1, and five large ones. In 926 cut queries every solution was already returned, and in 386 there was none to return. Four faulty accounts were each noticed: a truncated test, the other order, a price without its last two terms, and a search called finished once every solution is there.

| t, b, c | Fuel | Pairs tested by the reference | Payments looked at by the solver | Allocated by the draws, kB | By the interval, kB |
| --- | --- | --- | --- | --- | --- |
| 120, 120, 60 | 90 | 3,600 | 61 | 724 | 91 |
| 120, 120, 60 | 121 | 5,492 | 61 | 1,119 | 149 |
| 120, 120, 60 | 180 | 7,381 | 61 | 1,439 | 149 |
| 241, 120, 60 | 90 | 3,600 | 0 | 681 | 3 |
| 241, 120, 60 | 180 | 7,381 | 0 | 1,335 | 3 |

Allocation includes printing the answers, and excludes starting the program. **No time was measured**, so no timing slot was used and nothing is claimed about speed. In general the reference tests (b + 1)(c + 1) pairs when it finishes (`tried-all`), and the solver looks at one for each solution (`candidates-counted`).

## 7. Trust and limits

| Module | Class | Modules of ours reached | Builtin modules |
| --- | --- | --- | --- |
| `Numbers` | Verified core | 5 | 8 |
| `Interval` | Verified core | 10 | 8 |
| `Replay` | Verified core | 28 | 14 |
| `Controls` | Verified core | 29 | 14 |
| `Program` | Executable support, without `Agda.Builtin.Strict` | 31 | 14 |
| `ca12d/Main` | Outside both, since it does input and output | | |

`agda/caf2/run.sh roots` gave its verdict, compatible core, for the first four. No module of the step but the driver has a postulate. The six more builtins of `Replay` come with CA10F's module for the walk, which also proves things of generated programs. The step uses only `walk` and `single` from it.

- **Machine-checked:** everything in sections 2 to 5. **Observed at run time:** section 6.
- **Trusted:** Agda's checker, and for the compiled comparison its backend and GHC.
- **The relation is this one.** Two coins, of one and two units. Another set of coins needs another interval and another price.
- **The replay filters.** It still builds payments that it then drops for their price.
- **The status is that of two draws in this order.** Another policy for the fuel needs another status.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca12d/run.py check'`, about a minute, nearly all of it compiling. It compares with `agda/ca12d/recorded.txt`. CI doesn't run it.
- `agda/caf2/run.sh roots clients/CA12D/Numbers.agda clients/CA12D/Interval.agda clients/CA12D/Replay.agda clients/CA12D/Controls.agda`
- `agda/scripts/check.sh`, the whole pilot check. It finds the new group and its six refused files by itself.
- Versions: Agda 2.8.0.2 from `agda/toolchain.nix`, which is unchanged.

## 9. Recommendation

1. **Offer a solver beside a search, and not as a store or a scheduler.** Those have to keep the outcome. A solver may know more, and needs a result type of its own to say so.
2. **Connect a generated query in a later step** by proving its search equal to `reference`. `same-outcome` and `returned≅` then apply to it unchanged. This needs a review of the source's guard, which this step doesn't replace.
3. **Take `walk` out of CA10F's module on a second use**, so that a client of the walk doesn't reach the generator.

No decision of Tim's is needed for this step to land.
