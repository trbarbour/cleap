# CA39L — Reading the queues instead of testing the whole ledger

At a reachable look with **at least two queues**, the client's best interval
intersected with the sum of queue intervals equals the interval returned by
CA37S.queue-limits. This holds even when CA35D.verdict supplies a number. A
single queue can improve the result, so including that queue unconditionally
would change the observable answer.

The comparison concerns one look. Earlier published intersections, schedules,
payments and implementations are unchanged. The theorem does not claim a cost
saving. In particular it says nothing about the expense of forcing an otherwise
unused single queue.

## How global evidence reaches each queue

The following modules are under [CA39L](../../agda/clients/CA39L/).

1. Evidence.restrict and observe characterise the existence of a number on the
   actual CA35D ledger. For every ordered selection of mutually neighbouring
   members, a pair or triple must be answered (possibly by inference). For
   four, at least one of the four triples must fail the positive test. The
   converse walks the actual lists read by the verdict, including the list of
   uncovered fours. A missing triple cannot be treated as a zero.
2. Region formation can reorder members. When a new member joins previously
   separate regions, a clique among the older members can use only one of
   them. Order.split proves this for concatenation. Order.regions-order
   recovers the original order of every local clique by induction through grow.
   It uses symmetry of the Boolean apart test because the separation theorem
   can supply either orientation. Separate adapts the private suffix proof
   in CA36D.Split without changing its exports.
3. Project.restrict-to lifts local places through the family of region members.
   Distinctness is essential when renaming stored thirds. The proof uses
   CA37D.Own.unasked-same and extends its lookup argument to CA32P.known,
   including the maximum over all six orders of a triple. This transfers both
   missing-entry and positive tests. The local test sees all the evidence it
   needs even when the ledger stores an answer in another order.
4. Close.local combines these results. Close.observed invokes the landed
   number-closes on the actual new queue. It can close from its ordinary
   bounds before it ever needs the local verdict. Close.sum-met adds these
   endpoint inequalities. No arithmetic identity between independently
   truncated sums is assumed.
5. Symmetry checks the initial smaller-of-two high, the two writes of a pair,
   and the unchanged highs of a triple. Client carries the extra invariant
   alongside CA38L.Simpler's safety premises through the initial zero hints,
   ordinary solves and probes, including storage of all orders. The landed
   queue freshness proof transfers the comparison to the paced client.

## Why the readings are equal

[Client.two-queues](../../agda/clients/CA39L/Client.agda) uses the same finite
listing, exact meet, count, sound zero hints and lawful force premises as
CA38L.Simpler. It allows the choice, policy, steps, period, budget, pace,
initial look and list of grants with their own looks. Its field if-two
takes evidence that the resulting queued state has at least two entries.

With no global number, CA38L.Simpler.Against.the-same applies. With a number,
CA35D.Right.verdict-right identifies it with the size of the union. If the
client's own bounds meet, both readings already return them. Otherwise the
intersection with the sum lies inside a closed interval and contains the
true size. Compare.closed makes the endpoints equal to that number.
Equality here needs both the observation that the interval closes and
the proof that it is safe.

## Controls

[Controls](../../agda/clients/CA39L/Controls.agda) uses the original
CA38L.Controls runs with the glance policy. Each comparison reads the
current observation and the sum at the same state.

| Case | Solves | Queues | Ordinary reading with test | With sum |
| --- | ---: | ---: | --- | --- |
| Bridge still unknown | 4 | 1 | 20–28 | 20–28 |
| Empty bridge | 5 | 2 | 20–28 | 20–28 |
| Last pair known | 6 | 2 | 24 | 24 |
| Missing triple | 7 | 1 | 7–9 | 7–9 |
| Triple answered | 8 | 1 | 8 | 8 |
| Three occurrences of the same zero-column image | 1 | 1 | 1–3 | 1–2 |

The last family has true count one. Both intervals are safe. Only the sum
uses the extra information in the sole queue.

## Reproduction

Base #1761, [brief #1762](https://github.com/trbarbour/cleap/pull/1762).
From the repository root with Agda 2.8.0.2 and the project libraries available, run

```sh
for root in $(cat agda/ca39l/roots.txt); do agda -W error "agda/$root" || exit 1; done
agda -W error agda/test/refused/CA39L/One.agda
base=ab819a023895d5cc5451345a831ba019b23b910b
python3 agda/caf3/gate.py inventory --base "$base"
scripts/check-trace.sh
agda/caf2/run.sh roots $(cat agda/ca39l/roots.txt)
CLEAP_AGDA_BASE=$base agda/scripts/check.sh
```

Agda checked all nine core roots with fatal warnings. The client and control
import graphs contained no Strict. The refusal passed its split neighbour
then failed with `3 != 2 of type Nat`. In a disposable copy, replacing 24
by 23 also produced UnequalTerms. Inventory and trace passed. The roots
wrapper and full check need Nix and are left to CI.
