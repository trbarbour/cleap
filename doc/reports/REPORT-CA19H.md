# Report: step CA19H (settle payment status without a second walk)

25 December 2026 · Claude for Timothy Barbour · Brief [CA19H](../TASK-AGDA-CA19.md#ca19h) · Builds on [CA18B](REPORT-CA18B.md), [CA13D](REPORT-CA13D.md) and [CA11H](REPORT-CA11H.md) · Trace [`doc/trace/CA19H.md`](../trace/CA19H.md) · Base `c353322b` · Sources [`agda/clients/CA19H/`](../../agda/clients/CA19H), [`agda/test/refused/CA19H/`](../../agda/test/refused/CA19H), [`agda/ca19h/`](../../agda/ca19h)

## 1. Answer

**Yes. The status of a payment query is one comparison: it is complete exactly when the fuel is at least `b + c`.** Here `b` and `c` are the most coins of one and of two. The target doesn't matter.

- **The whole outcome is proved.** The pruned answers of CA18B with this status are exactly what the reference returns: payments, order, repetitions and status. This holds for every target, both bounds, every fuel and every budget of the solver.
- **No hypothesis is left.** The proof is about the program that the generator made, and its keys were settled in CA11H.
- **The compiled program doesn't walk the reference.** Paying 241 with up to 120 and 60 coins and fuel 90 made CA18B's version visit 100,011 nodes only to learn "cut". The direct version visits none.
- **The rule is about this query, and not about payments in general.** I generated a query that rejects a number of ones before it draws the twos. It can be complete with less fuel, and the rule is wrong for it.

**An extra finding.** When CA18B's settled report is compiled, it makes the pruned search three times, once for each part of the result that it uses. No earlier step had compiled it. The direct version uses one part and searches once.

The mathematics was nearly there. CA13D had proved the status rule for this very query. New here are the join with the pruned answers, the counts in compiled programs, and the account of what the rule rests on.

## 2. Which equality connects the two

1. CA18B's `Payment.tree-seen` says that the guard that it read, put back over the two numbers, is CA11H's generated tree `tree tied t b c`. So `answers-kept` and `same-result` end at the reference `result tied t b c m`, the search of that tree.
2. CA13D's `Tied.change-ends` starts at the same `result tied t b c m`, and gives its status as `b + c ≤ m`. It comes from CA11H's `closed`, which follows the generated program.
3. `Right.direct-right` puts the two together. No tree has to be translated.

| Statement | Name |
| --- | --- |
| The rule is the reference's status | `Right.rule-right` |
| **The direct outcome is the reference's outcome** | `Right.direct-right` |
| It is also CA18B's settled report | `as-settled` |
| It has the certificate for the generated source term | `direct-certified` |

The function `rule` takes three numbers and no tree. So its type already says that it can't walk one.

## 3. Equal values don't show who walks

`walking` is a control. It searches the reference, and then says what the rule says. It equals `direct` for all inputs (`walking-same`), and in closed cases Agda accepts this by `refl` (`not-told-apart`). So no theorem about outcomes tells them apart, and I counted instead.

GHC's own counters (`-fhpc`) say how often each function of a compiled program was entered. Neither the Agda sources nor the generated Haskell are changed for it. Each request ran in a process of its own.

| `t`, `b`, `c` | Fuel | Status | Reference nodes: reference and `walking` | CA18B's settling | **Direct** | Calls of the pruned search: CA18B's | **Direct** |
| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 4, 4, 2 | 5 | cut | 55 | 24 | **0** | 105 | **39** |
| 4, 4, 2 | 6 | exhausted | 67 | 0 | **0** | 113 | **39** |
| 9, 4, 2 | 3 | cut | 19 | 19 | **0** | 1 | **1** |
| 120, 120, 60 | 180 | exhausted | 249,061 | 0 | **0** | 29,258 | **9,754** |
| 241, 120, 60 | 90 | cut | 100,011 | 100,011 | **0** | 1 | **1** |
| 241, 120, 60 | 179 | cut | 243,207 | 243,207 | **0** | 1 | **1** |
| 241, 120, 60 | 180 | exhausted | 243,451 | 0 | **0** | 1 | **1** |

- **The control is noticed.** `walking` prints the same as `direct`, and its walk shows in the counts.
- **The reference's counts are the expected ones.** They equal CA18B's account in Python, which had not been compared with a compiled program before.
- **If only the status is asked for, the direct version searches nothing at all.** CA18B's version makes the pruned search twice for it.
- **When settling gains.** With enough fuel CA18B's cheap test already avoids the reference. The rule saves the reference walk only below `b + c`. The two extra pruned searches are saved at any fuel.

**Where the extra searches come from.** CA15E's `visit` takes a report apart and builds a new one. Agda unfolds it, and writes the call of the search once for each field. The Haskell that Agda generates shows this, and the counts are the same with and without GHC's optimisation in the five cases that I tried both ways. The results are right, and the work grows by at most the number of fields that are used. CA17F describes the same effect in other programs.

**All answers were compared too.** 2,580 queries with up to four ones and three twos, at every target and every fuel up to one more than enough, with three budgets: 23,220 requests agree with an account in Python that draws coin by coin and has no rule for the status. Five faulty rules are all noticed.

## 4. What the rule rests on

In CA13D's model of one draw, with any program `K` after it:

| Statement | Name in `Shape` |
| --- | --- |
| If a test follows both draws and is never cut, the rule holds, whatever the test is | `after-both` |
| If nothing that follows is cut once it has `c`, then `b + c` is always enough | `enough` |
| A complete run always had at least `b` | `at-least` |
| **The rule holds already if only the number 0 needs all of `c`** | `zero-decides` |
| If every number is rejected early, `b` alone is the price | `rejected` |

**The smallest example that I found outside the rule** is `early`, generated by the study's own command. It draws the ones, and rejects a number if the twos can't make up the rest. Pay four with two ones and one two, and fuel 2:

| Query | Result | Status |
| --- | --- | --- |
| `change` | `(2 , 1)` | cut |
| `early` | `(2 , 1)` | **exhausted** |

`early` rejects one and zero ones before it draws the twos, so it is done. The rule would say "cut", and `no-rule-for-early` refutes it.

**Rejecting early isn't enough to break the rule.** If a program only rejects sums that are too large, zero ones are never rejected, and the longest path stays. That is what `zero-decides` says. The rule fails when the small numbers are rejected.

For `early` itself I have the closed cases and the comparison of all 2,580 queries, where its status differs from that of `change` in 165. I didn't prove a formula for it. `Shape` is about the model, and nothing connects it with `early`'s generated tree for all inputs.

## 5. Controls

| Case | What happens | Name |
| --- | --- | --- |
| Both bounds zero | Complete without fuel | `no-coins` |
| One bound zero | The other bound alone decides | `one-bound` |
| One unit below the boundary, and at it | All three payments are there both times. First cut, then exhausted | `boundary` |
| No model | Below the boundary the walked part is complete and the outcome is cut | `no-model` |
| A solver without budget | The same outcome | `no-budget` |
| 241, 120, 60 with fuel 90 | Cut, for the reference too, without walking its 100,011 nodes in Agda | `recorded`, `recorded-reference` |
| The same with fuel 179 and 180 | Cut, then exhausted | `recorded-boundary` |

**Refused files**, each with an accepted twin: `OneShort`, `PriceOfTwos` and `EarlyFailure`.

## 6. Limits

- **One query.** The rule is proved for CA11H's `change`. CA18B's second query, with the fee, has the same two draws, but its tree has no such theorem yet.
- **Bounds that are known.** With an unknown bound, the draws would also pay for its choices.
- **The answers cost what they did.** Finding the hints still takes about 1.26 million key comparisons in the larger case. That is CA19G's subject.
- **Counts, not times.** I measured no time or memory, and claim no speed.

## 7. Recommendation

1. **Use the rule for this query** wherever its status is wanted. It replaces settling and needs no walk.
2. **For another query, ask whether every path that is not rejected early pays for all draws.** `after-both` and `zero-decides` say what to look for. If neither fits, keep CA18B's settling, which is right for every guard.
3. **Before CA15E's pruned search is timed or shared, let `visit` keep one search for all fields.** Otherwise a measurement counts the search up to three times. That is a change to a landed study, so I only name it.

No decision of Tim's is needed for this step to land.

## 8. Reproducing this

- `nix-shell agda/toolchain.nix --run 'python3 agda/ca19h/run.py check'` takes about four minutes. CI doesn't run it.
- `agda/caf2/run.sh roots $(grep '^clients' agda/ca19h/roots.txt)`: exit 0.
- `agda/scripts/check.sh` with `CLEAP_AGDA_BASE` set to the base commit: all eight parts passed.
- Agda 2.8.0.2 from `agda/toolchain.nix`, unchanged.
