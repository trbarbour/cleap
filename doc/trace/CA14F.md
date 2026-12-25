# Step CA14F: a payment by its rank, with its occurrence (25 December)

Source: `doc/TASK-AGDA-AFTER-528.md`, CA14F. Report `doc/reports/REPORT-CA14F.md`. The brief names the tree of #528. The step was started at `f0a38891230f9c362e47cf56b02aaf10f864aaab`, a later `main`, as the coordinator asked. The modules of CA10F, CA11E, CA11H and CA12D that it imports are the same in both. New files under `agda/clients/CA14F/`, `agda/test/refused/CA14F/` and `agda/ca14f/`, and the step's own lines in `agda/caf3/inventory/CA14F.tsv`.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| From landed CA12D and CA11H, nothing of CA13 or a sibling | The imports | The imports |
| The full feasible interval for x + 2y = t | `size`, `size-counts` | `impossible`, `ends` |
| A zero-based rank gives the pair and the exact charge directly | `payment`, `charged`; `rank-solves`, `rank-spent` | `refused/CA14F/RankFromZero`; 9,888 ranks |
| That position in the unfiltered reference | `at-rank`, `whole`, `unfiltered` | `all-three` |
| Its original occurrence evidence | `Occurrences.labelled`, `unlabelled`; `occurrence`, `only-place` | Labels compared in `run.py` |
| The same occurrence survives exactly when affordable | `survives`, `survived` | `at-4`, `at-5` |
| Rank before and place after the filter kept apart unless a theorem connects them | `after-filter` in general; `rank-kept`, `filtered` here | `moved`, `no-general-law`, `refused/CA14F/PlaceMoves` |
| Distinct evidence for out of range and above budget | `Selected`; `no-rank`, `too-dear`, `later` | `refused/CA14F/DearIsNotAbsent` |
| Endpoints, zero, a tie, an impossible total | `ends`, `nothing-to-pay`, `zero-bounds`, `tie`, `impossible` | By `refl`; `refused/CA14F/TieIsNotDearer` |
| A cut with a complete payment list | `complete-and-cut`, `says-nothing-of-the-end` | `refused/CA14F/CompleteIsNotEnded`; 460 queries |
| What survives projection to a constant visible answer | `shown-at`, `recovered`, `labels-differ`; `only-the-number`, `no-telling` | `hidden`, `order-hidden`, `refused/CA14F/SameLabel` |
| No new threshold solver | `lookup` compares one charge with the fuel | The imports |
| About the reference until a bridge to generated code is proved independently | `Generated` proves it, in a module that the others don't import | The generated program in `run.py` |

## Modules

All under `agda/`, with `--safe --cubical-compatible` in the file and `--safe -W error` from the library file.

| Path | Class | Modules of ours reached, itself included | Reachable builtins (`Agda.Builtin.`) |
| --- | --- | --- | --- |
| `clients/CA14F/Rank.agda`, `Lists.agda`, `Occurrences.agda`, `Ranked.agda`, `Projected.agda`, `Generated.agda`, `Controls.agda` | Verified core | 30, 30, 31, 33, 34, 36, 35 | Bool, Char, Equality, Float, Int, List, Maybe, Nat, Reflection, Sigma, String, Unit, Word; `Agda.Primitive` |
| `clients/CA14F/Program.agda` | Executable support | 38 | The same 14. No `Strict` |
| `ca14f/Main.agda` | Excluded: input and output, one postulate, no `--safe` | | Those and IO |
| `test/refused/CA14F/*.agda` | Excluded: six files that must be refused | | |

## Decisions, and what was rejected

**A label is the list of decisions, the first one first.** The alternatives were the pair itself and a tree with identities. The pair can't name an occurrence for a client that hides it by a constant, and would be right only because each payment occurs once. A tree would have needed a second proof that no identity repeats, which CA11H already has for the generated program. There the occurrence is its derivation.

**The labelled list is found through the unlabelled one.** Every answer has the label of its payment (`all-named`), and without labels the list is CA12D's. So no part of CA12D's proof is repeated.

**Order by one inequality.** The two terms for x and y are at most two together. A greater y makes up for them with one more coin and with a term of its own, since it isn't 0. That gives a charge that never falls, without the equation x + 2y = t.

**The bridge by the price, not by the shape of the tree.** The derivation of a payment is unique, and its price is the least fuel that returns it. The reference has the same least fuel. So `rank-price` needs nothing about the generated tree.

**Three results.** A `Maybe` with a reason beside it would allow a reason together with an answer.

**If this were designed afresh today** (Architecture §9): CA12D's reference would carry its labels from the start, and lose them by a projection.

## Left open

The correspondence of the reference's labels with the generated program's decisions, one by one.
