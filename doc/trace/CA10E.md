# Step CA10E: progress across fuel budgets (24 December)

Source: `doc/TASK-CA10E.md` (PR 453). Report `doc/reports/REPORT-CA10E.md`. New files only, under `agda/clients/CA10E/`, `agda/test/refused/CA10E/` and `agda/ca10e/`. The runtime, CA8's modules, `check.sh`, `ci.yml` and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| §1 Positions at `n` go to positions at `m`, for any decisions, tree and value | `Fuel.within`, `More.extend` | Accepted in the core's mode; `refused/CA10E/LessFuel` |
| §1 The two `sound` images agree | `within-reads`, `extend-reads` | `SamePlace`; `Controls.seven-moves` |
| §1 Injectivity through `find-sound` | `sound-injective`, `extend-injective` | Accepted |
| §1 Identity and composition, pointwise, by the fixed reader | `Budgets.only-one`, `extend-identity`, `extend-compose` | Accepted, for any proofs of `≤` |
| §1 Decided choices at zero fuel | `withinC` at `just`; `Controls.followed`, `stays` | By `refl` |
| §2 Exhaustion persists, and the ordered answers stabilise | `persists`, `stable` | `StableAfterCut` |
| §2 A sufficient budget from `height` and `exhausts` | `finishes`, `stable-from-height` | `OpenFuel` |
| §2 Sufficient against minimum | `need`, `enough`, `needed`, `need≤height`; `again-need`, `decided-need` | `OneTooFew` |
| §2 Through a fixed translation, and for the generated family | `Source.Through`, `family-reads`, `family-stable`, `up-to-least`, `up-to-stable` | The reader is CA8's `source`, by `refl`; `translations-matter` |
| §2 The premises for another scheduler | `Budgets`: `Provider`, `Nested`, `Ordered`, `Persistent`, `Finishes` | A provider without each: next rows |
| §3 No prefix | `late-left`, `not-a-prefix` | Lists written by hand |
| §3 Equal results, different derivations | `sevens`, `stay-breaks`, `first-is-another` | `SamePlace` |
| §3 No eventual exhaustion from per-budget laws | `silent`, `stuck` | `silent-never`, `stuck-never` |
| §3 No labelled inclusion from counts | `switching`, `switching-values`, `switching-loses` | `SwitchedOccurrence` |
| Shared checks: closure and modes of each root | `agda/ca10e/check.sh`, `closure.txt` | From clean, without the Cubical library |

## Decisions, and what was rejected

**The map is defined from an order-preserving sublist.** Defining it by itself would prove inclusion and leave the order of the answers to another induction. With the sublist, equality of the ordered lists follows from exhaustion and the order.

**The premises are separate, and not one record.** Each has a provider that lacks it and has what the brief might suggest is enough. One record would hide which conclusion needs which.

**Laws from the reader.** Identity, composition and injectivity could each be proved by recursion on the tree. From the reader they are one line each, and hold for any scheduler.

**`need` was added.** `height` alone can't say that a smaller fuel cuts. An existential statement that some least number exists would not say which.

**The adapter from the smaller certificate isn't written.** That interface belongs to CA10A, whose branch isn't imported.

**The controls are apart from the source link**, so that they can be checked in seconds.

## Left open

The premises for the right-first search (CA10B) and any other scheduler. Search of trees that aren't finite.
