# Report: step CA37P (a caller with targets and initial answers)

31 December 2026 · Claude for Timothy Barbour · Brief: CA37P in `doc/TASK-AGDA-CA37.md` (PR 1637) · Builds on [CA36P](REPORT-CA36P.md), [CA34A](REPORT-CA34A.md), CA34Q and CA35P · Trace [`doc/trace/CA37P.md`](../trace/CA37P.md) · Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1` · Sources [`agda/clients/CA37P/`](../../agda/clients/CA37P), [`agda/test/refused/CA37P/`](../../agda/test/refused/CA37P), [`agda/ca37p/`](../../agda/ca37p)

## 1. Answer

**The example needs no new interface. Changing `GivenAmount` should wait.** The caller has two steps to take, and both work with what has landed:

1. An amount that is computed is given with the number that it is: `number (price + fee , plus-right …)`. The proof takes five lines and is never computed at run time.
2. If an answer settles what is due, the caller applies that answer first. Then the amount is a number, and CA36P's `ask-after` takes it.

**A route that takes the evidence after the decisions is possible, and it is proved right.** With it, all answers can go to the search. It gives the same replies as applying the answer first, does the same work within 4%, and takes the same time.

**Without either, a settled choice costs a lot when the draws are large.** With 10⁹ due and x up to 100 the computed way takes 4.2 s, and both others less than 0.1 s.

## 2. The workload

A customer pays an order exactly. The source programs are in `CA37P.Order`, and the generator lifts and certifies them:

```agda
with-fee  b p e c = bundle b (p + e) c
maybe-fee b p e c = bind t ⇐ (p ⁇ (p + e)) inn bundle b t c
```

`bundle` draws x up to b, y up to x and z up to c. A row (x + y , z) pays x + 2y + 1 + 3z. The till may have answers before the search starts: about the draws, in CA34A's words ("x is 2", "y isn't x"), and whether the fee is due.

**The generator offers no route for either program** (`with-fee-offer`, `maybe-fee-offer`). In the first no test is at the end, and in the second a draw is not a call. So the caller has to use `bundle`'s offer, with the amount as its argument. `with-fee-is` and `maybe-fee-is` show that this is the same tree as the source program's.

| What is due | The caller's function | Evidence |
| --- | --- | --- |
| Typed in | `typed` | `refl` |
| Price and fee | `added`, or `added-computed` | `plus-right`, or none |
| The fee is a choice that is settled | `early`: apply the answer, then `typed` | `refl` |
| The same | `late`: all answers to the search, by the new route | `fee-settled`, about the amount after the decisions |
| The same | `late-computed`, by CA36P's caller | None |
| The fee is still open | `open-fee` | There is none, so it is computed |

## 3. The private route

```agda
Settled-target (checked p) γ δ = Σ Nat λ n → resolve δ (valueᴸ (owed p) γ) ≡ numᴸ n
```

`ask-settled` gives the solver this number, and the keys of the draws after the same decisions. CA36P's `Amount` asks for the number before the decisions. An amount with a choice has none then, also if the choice is settled (`TooEarly` is refused).

**This closes what CA36P's report left as a limit** (its section 8, second point).

It has only the settled outcome. A version that tells what is known at once was not built, since the example doesn't need the route.

## 4. What is proved

For every offer, supply, environment, solver budget, fuel and all decisions:

| Statement | Name |
| --- | --- |
| **`ask-settled` gives the ordinary search's outcome after the decisions:** rows, order, repetitions, status | `settled-right` |
| The tree after the decisions is the guard for the number given. The amount may have choices anywhere, also under a successor | `settled-guard`, `tested` |
| The keys are those of all draws after the decisions | CA36P's `list-if`, whose premise is exactly this evidence |
| A number from before the decisions is one from after them, and then the reply is CA36P's | `from-before`, `as-before` |

For the till, and all prices, fees, bounds, answers, budgets, fuels and supplies:

| Statement | Name |
| --- | --- |
| `typed`, `added` and `late` give CA34A's loops for the number that is due | `typed-right`, `added-right`, `late-right` |
| **Applying the answer first gives what the search with all answers gives** | `early-is-late` |
| While the fee is open the reply is the source program's | `open-is` |

The new part of the proof is that the test, after decisions, depends only on the amount after them. The amount is what `minus` takes from, so the proof goes along the other argument.

## 5. Closed cases

All hold by `refl`. The price is 4 and the fee 1. x is at most 2.

| Case | Result | Name |
| --- | --- | --- |
| No fee | (2 , 0) | `no-fee` |
| The fee | (3 , 0) in each way | `the-fee` |
| Still open | Both rows, (3 , 0) first, since the draws are made before the fee is asked | `still-open` |
| "y isn't x" | Nothing without the fee, (3 , 0) with it | `other-answers` |
| A price of 10⁶, with fuel and with one unit | Ended, and cut | `too-dear` |
| The landed route for the choice, open or settled | None | `landed-routes` |
| "x is 2" and the fee is due | 2 of the 4 keys are left. The answer about the fee takes none | `few-keys` |
| The fee is due, and the solver is told the price | The one row is lost, so the proof is needed | `wrong-number` |

**Refused:** the price where price and fee are due (`OtherBranch`), a number while the fee is open (`StillOpen`), and a number from before the decisions (`TooEarly`). Each has passing neighbours. Seven faults planted in `Route.agda` and `Till.agda` were each refused by Agda.

## 6. Compared and counted

**34,476 questions agree with an account in Python** that walks the rows and shares nothing with the Agda programs. It gives rows, order and status. 34,272 are asked in 15 ways, the other 204 in 14, with 10⁹ in the price, the fee or both.

**Only `added-computed` reads the amount to its end,** once each for the sum, the route, the decisions and the keys. All other ways enter each function equally often for 10⁹ and for 3·10⁹. The proofs are never entered.

Functions entered with "y isn't x" and a fee of 1:

| Way | Price 4, x up to 2 | Price 10⁹, x up to 20 |
| --- | --- | --- |
| Price and fee typed in as one number | 2,639 | 25,125 |
| `added`, with the evidence | 2,641 | 25,127 |
| `early`, the answer applied first | 2,671 | 25,378 |
| `late`, the new route | 2,708 | 26,135 |
| `late-computed` | 816 | 557,732 |

`early` looks at one decision less at each step, and builds no evidence about it. Each way makes the same number of calls to the draws (12 and 274).

## 7. Times

The median of seven rounds in mixed order after a warm-up, in ms for a whole process. An empty request takes 4.7 ms. Each run was limited to 10 s and 2 GB. The fee is due, and y isn't x.

| Price | x up to | `added` | `added-computed` | `early` | `late` | `late-computed` |
| --- | --- | --- | --- | --- | --- | --- |
| 4 | 2 | 4.7 | 4.9 | 5.2 | 5.0 | 5.5 |
| 10⁴ | 2 | 4.8 | 6.5 | 5.0 | 5.0 | 4.9 |
| 10⁶ | 2 | 4.7 | 284 | 4.7 | 4.7 | 4.9 |
| 10⁹ | 2 | 4.7 | stopped after 10 s | 4.9 | 4.6 | 4.9 |
| 10⁹ | 20 | 5.2 | not run | 5.2 | 5.5 | 10.3 |
| 10⁹ | 60 | 22.5 | not run | 23.6 | 22.6 | 454 |
| 10⁹ | 100 | 95.5 | not run | 95.9 | 97.2 | 4,160 |
| 54 | 20 | 23.8 | 23.6 | 23.9 | 23.5 | 10.3 |
| 174 | 60 | 1,377 | 1,299 | 1,292 | 1,340 | 451 |

**The last two rows are a warning.** There the amount is only a little less than the most that the draws can pay. The solver can then skip little, and its work comes on top: the ordinary search is two to three times as fast. This is a property of the installed solver, and holds for each way that gives it the number.

`added` and `typed` can't be told apart. [`times.txt`](../../agda/ca37p/times.txt) has the ranges and allocation, [`raw.csv`](../../agda/ca37p/raw.csv) the samples, and [`live.txt`](../../agda/ca37p/live.txt) the live data: 70 kB for 10⁵ due, against 7.4 MB for `added-computed`.

## 8. Recommendation

| Option | For | Against |
| --- | --- | --- |
| **Change nothing** (recommended) | The example is served by what has landed. The caller knows which answer settles the amount, since it built the choice | The caller must apply that answer itself |
| Offer `ask-settled` | The caller can treat all answers alike | A second kind of evidence, about decisions, for no gain in work or time |
| Let `GivenAmount` take answers | One interface | The review defers it until a caller shows a need. This one doesn't |

What would change this: a caller that gets decisions from elsewhere, and can't tell which of them settles the amount. `CA37P.Route` is ready for it.

The smallest useful addition for users is the lemma `plus-right`: the sum of two numbers, as a lifted value, is their sum. It could go beside `GivenAmount` in its documentation.

## 9. Limits

- Most of each short time is the start of the process. Differences below a millisecond can't be seen here.
- One workload, with one choice in the amount. The theorem for the route covers any number of choices.
- `run.py` is run by hand. CI checks the modules and the three refused files.
- No assumptions are left open. The core modules have no postulates.

## 10. Commands

| Command, in `agda/` | Result |
| --- | --- |
| `bash caf2/run.sh roots $(cat ca37p/roots.txt)` | Accepted |
| `python3 -B caf3/gate.py inventory --base d9903a84…` | Accepted |
| `nix-shell toolchain.nix --run 'python3 ca37p/run.py check'` | The recorded text. Building takes about eight minutes, the comparison 20 s |
| `mypy --strict ca37p/run.py` | No issues |
