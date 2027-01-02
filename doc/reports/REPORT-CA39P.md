# CA39P — Two working guards can give different replies

**The distinction is whether names alone already suffice.** At bound two there are
working single guards that give different replies, even with exactly the same complete
rows. Both examples below admit names alone. CA36A.Wider.decide gives those names priority,
so these are counterexamples for arbitrary Single witnesses, outside the branch that the
landed selector takes. When names fail, I found no difference in the tested range.
I have no general proof of equality at low fuel in that restricted case.

## Two separations

Use empty initial supply, z bound zero and the ordinary CA37B.Rows.beside-search.
A guard adds its pair to the condition for naming, then removes it after the draws.
The questions used to reach that pair still count.

1. Keep (2,1), (2,0) and (0,0). With guard (1,0) the possible x values are 2,1,0.
   On x = 2 the two y values need one question. The deepest path costs two.
   With guard (2,2), x takes one question and y at 2 can take two. At target zero
   and fuel two the former exhausts and the latter cuts. Both show no rows.
   At fuel three both exhaust. This is the first separation ordered by
   (x bound, target, z bound, fuel, size of condition, descending pair list, guards)
   in the finite grid.
2. Keep (1,1) and (0,0). Guard (2,2) leaves three x values and one y each.
   Guard (1,0) leaves two x values and an extra y at x = 1. At target one and
   fuel one the first shows nothing and the second shows (0,0). Both cut.
   At two both exhaust with just (0,0).

[Controls](../../agda/clients/CA39P/Controls.agda) constructs Named and Single
witnesses via names? and computes both outcomes. [Enough](../../agda/clients/CA39P/Enough.agda)
proves the positive result for any supply, condition, bound b, target and z bound c,
whenever both searches exhaust, in particular at any fuel at least b + b + c.
The landed Of.all gives the same ordered list with multiplicities, and exhaustion fixes
the status. No route equality or uniqueness of names is used.

## Independent comparison

[model.py](../../agda/ca39p/model.py) enumerates every nonempty x subset and every
shared y question setting (open, skip, stop) by depth. A draw always includes its final
remaining number. A surviving list of length n costs min(i+1,n−1) at zero-based index i,
since only the last alternative is free after the preceding questions. The script
checks that different settings giving the same support have identical costs.
Deleting each pair from every such support gives every condition with a working
Single, including the empty condition. Conditions absent from these groups have no
such guard. Compare all unordered pairs of distinct guards for each condition.
The cost of z is added to the cost of x and y. Exhaustion includes paths subsequently
rejected by the weight or guard. Matching rows are emitted in descending x, y and z
order with repetitions.

| Bound | Guard pairs when names fail | Different replies / comparisons | Guard pairs when names work | Different replies / comparisons |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 0 | 0 / 0 | 0 | 0 / 0 |
| 1 | 3 | 0 / 504 | 3 | 0 / 504 |
| 2 | 17 | 0 / 2,856 | 60 | 106 / 10,080 |
| 3 | 65 | 0 / 10,920 | 394 | 1,459 / 66,192 |

Each comparison uses one target 0–11, z bound 0–1 and fuel 0–6.
The extra check through bound six compares the maximum path length and the costs of all
retained pairs. These determine the whole fuel profile for any z bound and target.
Where names fail, all 229, 834 and 3,200 guard pairs at bounds four, five and six
respectively agree on this stronger test. This is finite evidence only.

## Public interface and private renames

The consumer here accepts two certified Single values and a fuel bound or two exhaustion
proofs. It needs **none** of the three CA38P.Statements selection facts. Its inputs
already contain the needed naming evidence. At low fuel, for an arbitrary pair of
certificates, even the truth of all three facts about the real selectors cannot force
these two replies to agree. The counterexamples are constructed with the real names?.

This does not remove any obligation from a caller promising to match the landed strategy
at every fuel. For that promise the CA38P route proof uses the names? proposal, the
from-plan exclusion order and the decide pair order. The tests give no necessity
result for any of those facts on the guard-only branch.

The disposable-copy test reuses CA38P's private renaming list. It also replaces
CA37B.Hidden's three references into CA35B.Run by the already proved CA38P.Reply
lemmas. The latter replacement is needed because CA37B.Rows imports that module even
though this consumer never reaches through a private name. No new selection statement
is installed and no landed source is edited.

## Reproduction

Base `ab819a023895d5cc5451345a831ba019b23b910b`, [assignment #1762](https://github.com/trbarbour/cleap/pull/1762).
With the project libraries available, run from the repository root

```sh
python3 agda/ca39p/model.py
agda -W error agda/clients/CA39P/Controls.agda
agda -W error agda/test/refused/CA39P/Same.agda
python3 agda/ca39p/renames.py
base=ab819a023895d5cc5451345a831ba019b23b910b
python3 agda/caf3/gate.py inventory --base "$base"
scripts/check-trace.sh
agda/caf2/run.sh roots $(cat agda/ca39p/roots.txt)
CLEAP_AGDA_BASE=$base agda/scripts/check.sh
```

Agda 2.8.0.2 checked both safe Cubical-compatible roots. The import graph includes
CA37B.Hidden and no Agda.Builtin.Strict. The unchanged consumer passed after private
renames with the public derivation substituted as described above. Same failed at
the intended UnequalTerms diagnostic, exhausted != cut of type Status, after its
neighbour passed. Forcing equality of the fuel-one rows in a separate copy gave
UnequalTerms on the empty list versus the singleton. The Python model, inventory
and trace passed. The last two commands require Nix, absent locally. CI must supply
the full audit and refusal discovery.
