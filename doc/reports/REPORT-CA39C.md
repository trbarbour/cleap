# CA39C — Which tied guards come first?

At the two-guard fallback, CA38B takes the lexicographically first working
list of extra pairs. Moving the final stop to the largest active bound gives
that order **when the last depth is free**. It cannot replace CA37Q's earlier
selection. Nothing here changes the selector or claims equal replies at low fuel.

## Order and the caller

[Order.routes](../../agda/clients/CA39C/Order.agda) lists successes in increasing
u, v, u′, v′ with v ≤ u ≤ b and v′ ≤ u′ ≤ b. The first point must be unwanted.
CA38B.Fast.second-at requires a later unwanted point and tests the twice marked table.
Order.first-route proves that the head, including the entire ordered answer list,
is exactly quick-two for every condition and bound. The empty list gives nothing.
CA38B.Fast.quick-two-is already links that function to find-two.

CA38B.Caller.carry consults this fallback only on CA37Q.Wide.no-route.
Names and written exclusions have priority, followed by CA37Q's search for one guard.
In the review's {(1,0),(1,1),(2,2)} at b = 2, writing the exclusion (2,1) first
selects it, despite (2,0) being smaller. Reversing those exclusions selects (2,0).
Deleting (1,1) as well needs two guards. [Controls](../../agda/clients/CA39C/Controls.agda)
computes the entire fallback list.

| Guards | First name | Second name |
| --- | --- | --- |
| (1,1), (2,0) | x-is 1 yes | y-below-x 1 no |
| (1,1), (2,1) | x-is 1 yes | y-below-x 1 yes |

## Why the last stop can move

Here is the counting argument, independently from the landed draw equations in CA35B.Depths.
For a nonempty condition let X be the active x values, M their maximum, L the largest
wanted x−y, and D the depths wanted with positive y. No yes before L is possible
because it cuts off depth L. An active row x therefore contains every depth of D
strictly below min(x,L), plus at least one remaining answer. Choose exactly X, skip
all unneeded earlier depths, leave the required ones open, then stop at L. This
attains every lower bound simultaneously. Every minimiser must therefore attain
each one and cannot add an inactive row.

If L belongs to D then a positive stop there is compulsory on every longer row.
A later result as well would exceed the minimum. For example, wanting (1,1) alone
forces depth zero, and moving it to one would lose that point. If L is absent
from D, a row x > L needs no particular remaining point. Stop at any K from L
through M. Each such row has one extra at y = max(0,x−K). Shorter rows end at zero.
The row M distinguishes every choice. For the empty condition every singleton
is a minimum superset, with (0,0) first.

[Last](../../agda/clients/CA39C/Last.agda) proves the moving part under the
explicit restriction of one survivor per continuation after a common prefix.
The prefix has only skips and open questions. unchanged and suffix connect it
to keeps. In residual coordinates m = M−L, k = K−L, x = row bound minus L,
forced proves the unique remaining depth must be min(x,k) by shortening the largest
draw. attains and unique realise each k. Within a row this extra comes before the
fixed extras at smaller depths. earliest proves the lexicographic comparison for
the full lists with a common prefix and arbitrary fixed intervening pairs. The
classification of minima above is a mathematical argument and a finite check.
The Agda order theorem does not assume that classification.

## Independent enumeration

[orders.py](../../agda/ca39c/orders.py) enumerates all three answers at every
depth of both draws. It deduplicates the resulting supports, then propagates
all smallest supersets down the subset lattice. For each condition it compares
the whole ordered family of extra lists to the prediction, including the empty
condition. Distinct counts are summed over conditions.

| b | Conditions | Nameable sets | Minimum supersets | Conditions with ties | Ties at minimum two |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 2 | 1 | 2 | 0 | 0 |
| 1 | 8 | 7 | 10 | 1 | 0 |
| 2 | 64 | 35 | 73 | 5 | 2 |
| 3 | 1,024 | 155 | 1,149 | 109 | 38 |
| 4 | 32,768 | 651 | 37,298 | 4,093 | 344 |

## Checks on #1761, with the brief from #1762

```sh
python3 agda/ca39c/orders.py
for root in $(cat agda/ca39c/roots.txt); do agda -W error "agda/$root" || exit 1; done
agda -W error agda/test/refused/CA39C/Later.agda
base=ab819a023895d5cc5451345a831ba019b23b910b
python3 agda/caf3/gate.py inventory --base "$base"
scripts/check-trace.sh
agda/caf2/run.sh roots $(cat agda/ca39c/roots.txt)
CLEAP_AGDA_BASE=$base agda/scripts/check.sh
```

Enumeration, Agda 2.8.0.2 roots, inventory and trace passed. No Agda.Builtin.Strict
in the two dependency graphs. Later failed at the second equality with UnequalTerms,
0 != 1 of type Nat. Reversing the success list in a copy gave the same diagnostic.
The final two commands need Nix, unavailable here. CI must confirm audit and refusal discovery.
