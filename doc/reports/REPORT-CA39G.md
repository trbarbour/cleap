# CA39G — The universe cap after ordinary counting

**At equal total credit, the capped interval is contained in the uncapped one.**
Its lower endpoint can only rise, its upper endpoint can only fall, and its width cannot increase.
The extra solve that spoils a lower bound in CA38R is real, but the cap cannot give that solve to a later region while the total is still open.

## Scope and proof

This uses #1761 (`ab819a023895d5cc5451345a831ba019b23b910b`) and the CA39G brief in #1762.
[Client.endpoints](../../agda/clients/CA39G/Client.agda) is about CA38R.First.run with
`client-first`, the same family of block occurrences in the same order, selection policy,
proved zero hints, period and natural credit on both sides. It assumes an enumeration
listing the union, as in CA38R.Right. The first projection of Within compares the lows
(uncapped ≤ capped), the second the highs (capped ≤ uncapped). Applying width-bound to that pair
compares high minus low with truncated natural subtraction.

The ordinary run is shared. It starts at zero and consumes the length of its paid list.
The direct phase gets the remainder, possibly zero. Only the initial high is cut to at most
2^j. Client.ledger uses CA38R.Handed.handed-safe for any sound ledger and enclosing limits.
Client.endpoints supplies those premises using CA38R.Right.sound and limits-inside.

* If the capped initial whole has met, direct returns it immediately. Both final intervals
  contain the same count, so this point belongs to the uncapped interval (Whole.finish).
* Otherwise let A be the capped high. The sum of the opened lows is strictly below A.
  Each opened low is at least its raw ledger low. Hence for every region its opened low
  is strictly below A minus the raw lows of all other regions (Regions.compare).
  This rules out a change in both the initial shut decision and the test at entry to turn.
  A smaller high supplied by the block walk itself applies to both sides.
* Inside one turn the next step is independent of the endpoints. One.walk proves equal
  paid counts, equal lows and ordered highs, including exhaustion at zero. The next region
  therefore receives the same credit. Induction over the ordered entries gives the same
  inequalities after summation and the final intersection. The uncapped whole was open too.

This concerns one handoff. It makes no claim that increasing fuel preserves an endpoint.
CA38R's stronger at-once result is unchanged.

## Controls

The artificial prefix has two copies of the two-row block x = true, z = false.
Compare opening it at 2–4 with shutting it at 2–2. Give the list nine solves,
follow the prefix by the four CA38R blocks at 0–12, and read the sum.

| Prefix | Suffix credit | Low | High | Width |
| --- | ---: | ---: | ---: | ---: |
| Open | 8 | 7 | 9 | 2 |
| Shut | 9 | 6 | 8 | 2 |

Controls.eight and nine compute the sums. More.agda changes just the second low to 7.
This artificial change of one part is impossible as a cap-induced transfer in the real run.

For a real ledger, append the two copies to the four blocks. They cover exactly the two
missing rows. Use if-gaining, by-position, all pairs and no period. Reachable checks two
regions at credit 20. The table separates ordinary and regional payments.

| Credit | Cap | Ordinary | Regional | Low | High | Width |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 20 | off | 11 | 0 | 8 | 8 | 0 |
| 20 | on | 11 | 0 | 8 | 8 | 0 |
| 8 | off | 8 | 0 | 8 | 9 | 1 |
| 8 | on | 8 | 0 | 8 | 8 | 0 |

At 20 the nine unused solves cannot reach the suffix. At eight the cap strictly improves the high and the width.

## Reproduction from the repository root

```sh
for root in $(cat agda/ca39g/roots.txt); do agda -W error "agda/$root" || exit 1; done
agda -W error -i agda/test/refused agda/test/refused/CA39G/More.agda
base=ab819a023895d5cc5451345a831ba019b23b910b
python3 agda/caf3/gate.py inventory --base "$base"
scripts/check-trace.sh
agda/caf2/run.sh roots $(cat agda/ca39g/roots.txt)
CLEAP_AGDA_BASE=$base agda/scripts/check.sh
```

Agda 2.8.0.2 checked the six safe Cubical-compatible roots.
More failed at the false equality with UnequalTerms, 6 != 7 of type Nat, after the neighbour passed.
Changing two regions to one in a disposable Reachable copy gave UnequalTerms, 2 != 1.
Inventory and trace passed. The last two commands require Nix, unavailable locally.
CI must supply the closure audit, refusal discovery and full checks.
