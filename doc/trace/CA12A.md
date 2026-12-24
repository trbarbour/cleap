# Step CA12A: answers by increasing price (24 December)

Source: `doc/TASK-AGDA-AFTER-488.md`, CA12A; `doc/REVIEW-AGDA-THROUGH-488.md`. Report `doc/reports/REPORT-CA12A.md`. Starting commit `358a91a1`. New files only, under `agda/clients/CA12A/`, `agda/test/refused/CA12A/` and `agda/ca12a/`. It imports landed modules only: `Kics`, CA10E, CA11E and, through CA11E, CA10B. The script also uses CA10F's workload.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Keep the current price layer and the next | `Layers.sweep`, `layers` | Accepted; 60 random trees |
| Follow decided choices in the current layer | `settle` | `again-ranked`, `before-ranked` |
| Defer both children, with separate decisions | `staged` | `leaky-again`; `refused/CA12A/SiblingDecision` |
| Stop at the budget and keep evidence of unresolved work | `waiting`, `resume`; `divided`, `waiting-price`, `resumed` | `residue-left`; `NothingWaits` |
| No second look at the root, no sorting | The definition of `layers` | By reading; `same-work` counts each node once |
| Nondecreasing prices | `by-price`, `nondecreasing` | Accepted; sorted lists in `layers.py` |
| Soundness, injectivity, coverage at every fuel, with duplicates | `paidˡ`, `read-onceˡ`, `boughtˡ`, `as-depth-first` | `sevens-ranked`; `BeyondTheBudget` |
| Status separately, against the reference | `same-status` | Uses no price; `barren-ranked` |
| A stable tie rule | `by-price` with `Before`; `depth-first` | `turned-sevens`; `TieFromTheRight` |
| A larger budget preserves a prefix | `extended` | `resume` compared at every fuel |
| Where list equality with depth first fails | `lists-differ` | `SameList` |
| Shared key; deep left against shallow right; a failing branch | `again`, `deep`, `residue` | By `refl` |
| Layer width and work to the first answer on small trees | `widest`, `firstˡ`, `firstᴰ`; `doubles`, `same-work` | 289 equations, and those of the samples |

## Inventory

| Path under `agda/` | Class | Effective options | Builtins reached |
| --- | --- | --- | --- |
| `clients/CA12A/Layers.agda`, `Account.agda`, `Order.agda`, `Ranked.agda`, `Work.agda`, `Controls.agda` | Verified core | `--safe --cubical-compatible`, `-W error` | Bool, Equality, List, Maybe, Nat, Sigma, Unit, and `Agda.Primitive` |
| `test/refused/CA12A/` (5 files) | Refused cases, outside both classes: each must fail | The same | |
| `ca12a/layers.py`, `closure.txt` | Replay script and record; no Agda | | |

There is no executable support and no foreign code.

## Decisions, and what was rejected

**The proof is about any layer, and not about a tree.** A run is then a sequence of equal steps, and the statement that is carried along is a bijection: the derivations behind a layer are those returned and those behind the next one. Soundness, injectivity and coverage are read off it.

**The order is stated on derivations.** "Prices don't decrease" leaves ties open. With `Before` the order of any two positions is fixed.

**What waits is the next layer, and not the open choices.** Going on is then the same function again.

**The search stops where nothing waits**, so a large budget costs nothing on a small tree. This needs one more clause in most proofs.

**Nodes are counted, not seconds.** The brief asks for width and work on small trees, and counts are exact and reproducible.

## Left open

A compiled probe of demand and memory. Another store for the decisions.
