# Report: step CA24G (where the price rises or falls along the line)

26 December 2026 · Claude for Timothy Barbour · Brief: CA24G in `doc/TASK-AGDA-CA24.md` (PR 866) · Builds on [CA13D](REPORT-CA13D.md) and [CA23N](REPORT-CA23N.md) · Trace [`doc/trace/CA24G.md`](../trace/CA24G.md) · Base `01be3ec847ba15075c2f918e327ed5881e20bc81` · Sources [`agda/clients/CA24G/`](../../agda/clients/CA24G), [`agda/test/refused/CA24G/`](../../agda/test/refused/CA24G)

## 1. Answer

**For a coin worth 2 or more, the price never falls from one solution to the next,** if the ones are drawn first. So the fuel pays for the front of the line of solutions, and one failed test ends the list. If the coins are drawn first, the same line is read from its other end: the price never rises, and the first test that succeeds is the start. That is why CA23M's list of fees has a start and no gaps.

**CA11H's generated `change` returns this front, for every target, both bounds and every fuel** (`Change.change-front`). Order, multiplicity and status are included. What a cut has lost is one piece at the end of the line (`Change.no-hole`).

**For a coin worth 1 the statement is false.** With `x + y = 2`, up to two of each and fuel 3, CA23N's generated search finds `(2 , 0)` and `(0 , 2)`, and not `(1 , 1)` between them.

## 2. The price

A draw goes down from its bound `n` to a number `u` and pays `n - u` units, and one more if `u` isn't 0. `Price.draw-price` proves this of CA13D's draw. A pair costs the sum of its two draws:

> `price = (b - x) + [x > 0] + (c - y) + [y > 0]`.

On the line `x + a·y = t`, one coin more takes away `a` ones. The first two terms grow by `a`, the next two fall by 1, and the signs can take back 1, when the ones run out. The sum is `a - 2` or more. So it doesn't fall for `a ≥ 2`, and for `a = 1` it can.

## 3. What is proved

| Statement | Coin | Where |
| --- | --- | --- |
| The answers are the solutions whose price is within the fuel, in order, each once | every coin, also 1 | `Price.request-sifted` |
| The price doesn't fall along the line | 2 or more | `Price.line-rises` |
| The answers are the front of the line | 2 or more | `Price.request-front` |
| With the line reversed, the price doesn't rise, and what is paid for is the end of it | 2 or more | `Price.coins-first-falls`, `coins-first-end` |
| The generated `change` returns that front, with its status | 2 | `Change.change-front` |
| Answers and lost solutions together are the line | 2 | `Change.no-hole` |
| Rising, falling, front and end are all wrong | 1 | `Controls.not-rising`, `not-falling`, `not-front`, `not-end` |

`Runs` holds the part about lists alone: for a price that never falls, choosing by price is the same as stopping at the first failure.

**What was known before.** CA13D had proved that this price doesn't fall (`Threshold.due-mono`, with the target added), and that `change` returns an interval. New here are the price read from the draws themselves, the choice by price for every coin, the reading from the other end, and the refutation against a generated search. CA13D had shown the failure for a coin worth 1 on its model only.

## 4. Where the generated program ends

Only `Change` and `Controls` name a generated program. No generated query with a coin worth 3 or more has landed, and none that draws the coins first without a fee. For these, `Price` speaks about CA13D's two draws, and there is no certificate for a source program. The report doesn't claim one. A new query would need the generator's command and a link such as `CA13D.Tied`.

## 5. Cases

All by `refl` in `Controls`.

| Query | Prices along the line | Result |
| --- | --- | --- |
| `x + 2y = 4`, 4 ones, 2 coins | 3, 5, 5 | none for fuel 2, one for 3 and 4, all three for 5 (cut) and 6 (exhausted) |
| `x + 3y = 6`, 6 ones, 2 coins (model) | 3, 6, 7 | two for fuel 6 |
| `x + y = 2`, 2 and 2 | 3, 4, 3 | the two ends for fuel 3, all for 4 |
| `x + 2y = 2`, 2 and 2, the neighbour | 3, 3 | the front, for fuel 3 |
| `x + 2y = 0` | | `(0 , 0)`, exhausted |
| `x + 2y = 3`, 0 ones | | none, exhausted |

The planning thread had enumerated coins worth 1 to 5 in Python before the proof (`round-866`, project files): no gap for 2 to 5, and 605 for 1.

## 6. Limits

- "Doesn't fall" is not "rises": for `a = 2` neighbouring solutions can cost the same, so one unit of fuel can add several.
- The price is that of numbers drawn one by one from the top. Another supply of numbers has another price.
- Nothing was compiled or timed.

No decision of Tim's is needed for this step to land.
