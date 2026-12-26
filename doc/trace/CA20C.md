# Step CA20C: total assignments and path completions (26 December)

Source: `doc/TASK-AGDA-CA20.md`, CA20C; `doc/REVIEW-AGDA-AFTER-653.md`. Report `doc/reports/REPORT-CA20C.md`. Base `790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54`. The branch starts at `3c559b9`, whose `agda/` is the same. New files only, under `agda/clients/CA20C/`, `agda/test/refused/CA20C/` and `agda/ca20c/`, and the step's own `agda/caf3/inventory/CA20C.tsv`. Shared sources, earlier studies, `check.sh`, CI and the pin are unchanged. Nothing comes from another CA20 package or an open branch.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA19B's words, and a list of requested keys that covers the plan | `Partition.Asks-only`, `covers`; `completions` and `follow` of CA19B | `not-uncovered`, `KeyLeftOut` |
| Mutually inverse maps for sufficient fuel | `Match.satisfying≅occurrences`, `satisfying≅derivations` | Accepted for all plans; `third` |
| Bridge to the existing reader | `Ends.searched`, `occurrences` | Accepted for all trees and fuels |
| Presets, repeated keys, guards, unused variables | `Consistent` rows; `Covers` asks only for open keys | `preset`, `repeated`, `mixed-at-three`, `unused` |
| Partition at finite fuel | `Match.partition`, `won-result`, `lost-result`, `stopped-by-price` | `mixed-at-two`, `prices`, `StoppedAsFailed` |
| The three-bit example, and the failed list equality | `Controls.three` | `three-tables`, `no-priority`, `LiteralOrder` |
| A permutation | `Order.permutation`, `counted` | `three-permutation`, `moved` |
| A sufficient condition for literal order | `Order.Ordered`, `literal`, `block-ordered`, `conditional-ordered` | `skipping-literal`, `skips`, `SkippedKey` |
| Total assignment order against the order of the path projection | Report section 5 | `numbers`, `projections-agree` |
| A constant return function | `sevens` | `four-sevens`, `order-unseen`, `own-routes`, `ValueForPath` |

## Audit of the roots

All six are in the class verified core, with the options `--safe --cubical-compatible` under the library file's `--safe -W error`: `CA20C.Ends`, `CA20C.Assign`, `CA20C.Partition`, `CA20C.Match`, `CA20C.Order` and `CA20C.Controls`, each at `clients/CA20C/<name>.agda`. Beside each other they reach `Kics.Base`, `Kics.Bag`, `Kics.Outcome`, `Kics.Runtime`, modules of CA13H, CA14C, CA15A, CA15C, CA18D and CA19B, and the builtin modules `Agda.Primitive` and `Agda.Builtin.` `Bool`, `Equality`, `List`, `Maybe`, `Nat`, `Sigma`, `Unit`. Nothing is excluded. The files under `test/refused/CA20C/` are tests that must fail, and no root imports them.

## Decisions, and what was rejected

**Ends of paths, not only answers.** The search returns answers and one status. A partition needs to know which paths failed and which were stopped, and `ends` keeps that. It is no parallel model, because `searched` reads the search's own outcome off it for every tree.

**The theorems are about trees, and plans are an instance.** Induction on a plan would need CA19B's branches and their guards at every step. A tree has two cases with work in them. `runs-tree` returns to the plan, so the specification a caller reads has no tree.

**One row at a time.** The correspondence is stated for each assignment, so the maps can't exchange two rows. A bijection between the whole sets would allow it.

**Coverage asks for open keys only.** Requiring presets in the request would exclude valid clients.

**The order condition is about the first open key.** "The keys come in the order of the request" was rejected: `skipping` meets it and fails.

**No deduplication, and no pairing by value.** `sevens` has four equal answers.

## Left open

Whether `Ordered` is also necessary. The numbers of the positions as one function on the list.
