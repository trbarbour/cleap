# Step CA20F: the sum's keys for the hints, other evidence for the status (26 December)

Source: `doc/TASK-AGDA-CA20.md`, CA20F (PR 691). Starting commit `790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54`, with CA15E as it was before CA20H. Report `doc/reports/REPORT-CA20F.md`. New files only, under `agda/clients/CA20F/`, `agda/test/refused/CA20F/` and `agda/ca20f/`, with their lines in `agda/caf3/inventory/CA20F.tsv`. The runtime, the generator, CA18B, CA19F, shared modules, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Start at CA19F's checked package | `Use.ask`, `ask-quick` take its `Offer` | `Right`, for every offer |
| Derive the keys that the sum reads | `Support.support` | `Enough.support-reads` |
| Prove that this smaller set suffices for the hint's soundness | CA18B's `justified`, which holds for any list; nothing is left out | `Right.answers-right`; `Enough.support-tells` |
| Independent price evidence for all draws | `Evidence.all-draws`, in `Judge` | `Right.covered-ends`, `verdict-right`, `outcome-right` |
| Or unknown status, and settle | `Evidence.none`; `Judge.finish` | The same theorems; `wider-says`, `wider-settled` |
| `wider`, with its unused open draw | CA19F's offer | `wider-keys`, `wider-work`, `wider-says` |
| A dependent draw that repeats a key | CA19F's `weighed-in` | `weighed-keys`, `weighed-says`, `each-time` |
| Check both equations | | `terms`, `trees`, by `refl` |
| The reason given on fallback | `Offer.ordinary`; `Judge.Why` | `reasons`, `wider-says` |
| Remove a genuinely used key and make the control fail | `Controls.but-first`; engine `x` | `less-pruned`, `wrong-status`, `wrong-repeated`; refused `ForgottenKey`; `run.py` |
| Reject the rule that an unused bit costs zero | `carried`; `unused-is-free`; engine `z` | `not-free`; refused `UnusedIsFree`, `UncoveredDraw`; `run.py` |
| Inspected keys and solver work, with the discovery of duplicates | `run.py` | `recorded.txt` |
| No change to the real generator | | No other file changed |
| Beyond the brief: the sum's keys price skipped subtrees | `Behind`; `Evidence.the-sum's` | `Right.skipped-lost`, `verdict-right`, `outcome-right` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA20F/{Support,Enough,Behind,Judge,Use,Right,Queries,Controls}` | Verified core | None |
| `clients/CA20F/Program` | Executable support | `Char`, `String` for requests |
| `ca20f/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA20F/*` | Refused | None |

## Decisions, and what was rejected

**The keys are computed and not handed over.** They could be a field of the package with a proof. Computed from the sum and the numbers, they need no proof for each query, and a producer can't get them wrong.

**A variable that comes twice is read once**, at its last place, as CA18B's hints do it. Repeats between two variables are found by CA19F's `distinct`, unchanged.

**The evidence has its own list of keys.** CA15E's test counts the solver's unknowns. With fewer unknowns it would silently have become the rule that the brief rejects. Now the list that is counted is named by the user, and each name has its theorem.

**The sum's keys as evidence are an addition, and not a replacement.** The brief asks for the draws' price or for an unknown status. Both are there. The third kind was added because it is provable, and because it is the one that helps `wider`.

**An unknown status has a reason.** "No evidence" can be mended by asking for some, "too little fuel" by more fuel.

**The front of a tree is a tree of its own.** `Behind` compares the hinted tree with the same tree that ends in a success where the guard ends. The alternative, a mark on each node, would change CA15E's data type.

**`impossible` says nothing if there are no unknowns.** This is CA18B's definition. A sum without keys has no choice either, so there is nothing to skip (`no-keys`).

## Left open

An index for the keys (CA19G has one for the payment). CA13D's rule as evidence, without counting keys. Times.
