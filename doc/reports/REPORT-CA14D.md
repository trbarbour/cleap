# Report: step CA14D (two draws of one denomination, answered without enumeration)

25 December 2026 · Claude for Timothy Barbour · Brief [CA14D](../TASK-AGDA-AFTER-528.md#ca14d) · Review [through 553](../REVIEW-AGDA-THROUGH-553.md) · Trace [`doc/trace/CA14D.md`](../trace/CA14D.md) · Base `996a0f8648` · Sources [`agda/clients/CA14D/`](../../agda/clients/CA14D), [`agda/test/refused/CA14D/`](../../agda/test/refused/CA14D), [`agda/ca14d/`](../../agda/ca14d)

## 1. Answer

**At most ten operations give all affordable payments, at any fuel.** Take x + y = t with x ≤ b and y ≤ c. The affordable payments, by increasing y, have one of four shapes: none, one, an interval, or the two ends y = 0 and y = t with nothing between them. `affordable` returns the shape with its numbers of y coins. Two more operations count the payments.

**The expansion of that answer is the search.** `same-outcome` says that the two draws return exactly this list, in this order, with status `exhausted` if b + c ≤ fuel and `cut` otherwise. It holds for every target, both bounds and every fuel.

**An interval isn't enough here.** For b = c = t = 2 and fuel 3 the payments (2, 0) and (0, 2) are affordable and (1, 1) isn't. `no-interval` proves that no first and last y describe that. A scan that stops at the first payment it can't afford returns (2, 0) and loses (0, 2) (`stops-early`).

**This is a model of two draws.** No generated program with this equation is involved. I also wrote CA13D, which leaves this case out. Nothing of it is imported, copied or appealed to.

## 2. The price

A draw from b spends one unit for each number above 0 that it looks at, and 0 comes free after 1. So x costs b − x + [x > 0], where [ ] is 1 if the condition holds and otherwise 0. For x + y = t the coins cancel out of the sum:

> price + t = b + c + [x > 0] + [y > 0].

| Payment | price + t | Shown by |
| --- | --- | --- |
| Strictly between the ends, 0 < y < t | b + c + 2 | `interior` |
| y = 0, for t > 0 | b + c + 1 | `first-end` |
| y = t, for t > 0 | b + c + 1 | `last-end` |
| y = 0 = t, where the two ends are one payment | b + c | `only-end` |

The feasible payments are those with t − b ≤ y ≤ min(c, t). The end y = 0 is among them if t ≤ b, and the end y = t if t ≤ c. That the draws return a payment exactly when it is feasible and its price fits is proved from the draws, in `Agreement`.

## 3. The procedure

Let w = b + c and s = t + fuel. Only s against w, w + 1 and w + 2 matters.

| s | Affordable | Shape |
| --- | --- | --- |
| below w | nothing | none |
| w | the payment for t = 0 | one, or none if t > 0 |
| w + 1 | the feasible ends | none, one, two separated ends if t ≥ 2, or the interval 0 to 1 if t = 1 |
| w + 2 or more | every feasible payment | none, one or an interval |

`affordable-right` proves that the answer has every affordable payment, no other, and the proper shape: an interval has at least two payments, and separated ends have something between them. So t = 0 counts once, and ends that meet aren't told twice.

**The count of operations is about the text that runs.** The procedure is a value of a small type of programs, whose steps are +, − and ≤ on two numbers. `run` executes it, and `ten` bounds every path by ten, whatever the calculations give. Nine isn't a bound (`refused/CA14D/NineOperations`).

**Operations aren't bits.** One operation is one unit here for numbers of any size. On numbers of n bits, each of these costs time that grows with n, so the bit complexity isn't constant. Agda's checker and the compiled program use big integers for them. Writing out the payments costs their number in addition, up to t + 1.

## 4. When the search has ended

The rule for this tree of draws is b + c ≤ fuel (`reference-ends`). The dearest path draws 0 twice and costs b + c, whether or not it is a payment.

| t, b, c | Fuel | Search | Shown by |
| --- | --- | --- | --- |
| 4, 2, 2 | 2 | (2, 2), cut | `all-there-and-cut` |
| 4, 2, 2 | 4 | (2, 2), exhausted | the same payments, another status |
| 5, 2, 2 | 3 | nothing, cut | `impossible-cut` |
| 5, 2, 2 | 4 | nothing, exhausted | `ends-from` |

`needs-the-fuel` proves that no rule gives the status from the target, the bounds and the answer when the fuel is left out. A request that includes the fuel determines it. For t > b + c there is no payment at any fuel (`impossible`). That proves impossibility only, and the search may still be cut.

## 5. Controls

| Case | Result | Shown by |
| --- | --- | --- |
| t, b, c = 2, 2, 2 at fuel 2, 3 and 4 | none; the two ends; all three. Cut, cut, exhausted | `gap`, `gap-shapes` |
| 3, 1, 5 at fuel 3, 4 and 5 | none; y = 3; y from 2 to 3 | `only-last` |
| 3, 5, 1 at the same | none; y = 0; y from 0 to 1 | `only-first` |
| 5, 3, 3, where neither end is feasible | none at fuel 2, all at fuel 3 | `no-end-there` |
| t = 0 | one payment, count 1 | `nothing-to-pay`, `no-coins` |
| t = 1 | the ends are neighbours, so an interval | `neighbours` |
| One bound 0, both bounds 0 | one; none | `zero-bounds` |
| t > b + c | none at every fuel | `impossible` |

Each of the six refused files has an accepted twin before the refused line: a scan that stops at the gap (`StopsAtTheGap`), an interval across it (`AcrossTheGap`), t = 0 counted twice (`ZeroCountedTwice`), neighbours told as separated ends (`EndsAreNeighbours`), an empty answer taken for the end of the search (`EmptyIsNotEnded`), and nine operations (`NineOperations`).

## 6. The compiled comparison

`agda/ca14d/run.py` spends the fuel unit by unit over both draws, and knows no price and no shape. It compares the compiled draws and the compiled answer with that, in list, order, status, shape and count. The grid is b and c up to 6, every t up to b + c + 1 and every fuel up to b + c + 1, with some queries for bounds 40 and 30. The outputs are in [`recorded.txt`](../../agda/ca14d/recorded.txt).

All 3,618 queries agree: 2,049 with none, 586 with one, 927 intervals and 56 with separated ends. In 747 the search is cut although it returns every payment, and in 303 it is cut and there is none to return. Four faulty accounts are each noticed: stopping at the first payment that is too dear (91 queries), filling the gap (56), counting t = 0 twice (99), and taking the search for ended when all payments are there (1,050).

**No time was measured,** and nothing is claimed about speed.

## 7. Trust and limits

| Module | Class |
| --- | --- |
| `Model`, `Solver`, `Agreement`, `Controls` | Verified core |
| `Program` | Executable support, without `Agda.Builtin.Strict` |
| `ca14d/Main` | Outside both, since it does input and output |

- **Machine-checked:** sections 2 to 5. **Observed at run time:** section 6. **Model assumption:** one operation is the unit of cost.
- **Trusted:** Agda's checker, and for section 6 also its backend and GHC.
- **Two draws in this order, and this fuel policy.** Another order, a third coin or another charge needs another price and another rule for the status.
- **The two draws are CA10F's `walk` and CA12D's test.** So the core reaches the generator's modules through these imports, and doesn't use them.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca14d/run.py check'`, under two minutes, most of it compiling. CI doesn't run it.
- `agda/caf2/run.sh roots $(grep -v '^#' agda/ca14d/roots.txt)`
- `agda/scripts/check.sh`, the whole pilot check. It finds the new group and its six refused files by itself.
- The smallest witness: `gap` in `agda/clients/CA14D/Controls.agda`.
- Versions: Agda 2.8.0.2 from `agda/toolchain.nix`, which is unchanged.

## 9. Recommendation

**Accept the four shapes as the direct answer for two bounded draws of equal coins.** Keep the status separate, by its own test of b + c against the fuel. Don't stop a scan at the first unaffordable payment.

Link a generated query for x + y = t only when a client needs one. Its search would have to be proved equal to `reference`, and the rest then follows. No decision of Tim's is needed for this step to land.
