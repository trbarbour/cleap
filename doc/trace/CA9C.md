# Step CA9C: how sharing and partial demand compose (24 December)

Source: [`doc/TASK-CA9C.md`](../TASK-CA9C.md) (PR 436). Report [`doc/reports/REPORT-CA9C.md`](../reports/REPORT-CA9C.md). Base `68e2d39`. New files only: `agda/clients/CA9C/`, `agda/test/refused/CA9C/`, the report and this page.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| §1 occurrences with the alternatives they read | `Universal`: `Occ`, `report` | `was-read` |
| §1 product, projections, uniqueness; where allocation enters | `Universal`: `pairing…`, `product≅`, `allocated-apart` | Agda; `Cases.fresh-four`, `fresh-product` |
| §1 pullback of total reports, square, factorisation, uniqueness, diagonal | `Universal.Total`, `diagonal≅` | Agda; `Cases.shared-two`, `shared-pullback` |
| §1 witnesses of agreement aren't counted | `Partial.compatible-prop`, `tables` | Used in every inverse law |
| §2 extension order, compatibility, least extension, uniqueness, no common extension | `Partial`: `Into`, `Agree`, `merge-least`, `least-unique`, `no-common` | Agda |
| §2 restriction; hidden conflict | `Partial`: `restrict-merge`, `restrict-least`, `At.no-global` | Agda; refused `HiddenConflict` |
| §2 least extension against pullback | `Partial`: `full-equal`, `equal-full`, `full-merge`, `At.no-report` | Agda |
| §2 comparison both ways, values and labels; no completions | `Pairs`: `pairs≅`, `pairs-end`, `any-completion`; `Universal.π-value`, `π-report` | Agda |
| §2 bridge to CA4B | `Bridge` | `pair-demand`, `shared-parts`, `fresh-source`, `shared-source`, `first-only` |
| §2 failure of the proposed correspondence, smallest counterexample | `Cases.no-common-label` | Agda, for any type of labels |
| §2 evaluation order apart | `Cases.no-status-from-pairs` | Agda |
| §3 the table of controls | `Cases`, sections 1 to 7 | Lists written by hand, by `refl` |
| §4 folds, uniqueness, permutation, duplicates | `Observers`: `fold…`, `bag-score`, `set-score` | Agda; refused `ListingAsBag`, `CountAsSet` |
| §4 separating observers, no reconstruction | `Observers`: examples, `no-order`, `no-multiplicity` | Agda |

## Decisions, and what was rejected

**General search trees, and not a small language of their own.** The brief allows a finite fragment. CA4B's `follow` and `led` already work for any tree, so the general theorem costs no more, and the controls run on the actual search. A new syntax would have needed a second bridge.

**One notion of joint computation, `Joint`.** It says only that a tree succeeds under fixed decisions exactly when both sides do. Both orders of two demands, the observer of pairs and the joint demand on a shared value are instances, so the comparison is proved once.

**Compatibility is a test's result.** As a function type it can't be proved to have at most one element in the core. Assuming function extensionality was rejected.

**Statements by lookup, with no freshness premise.** The alternative was to require that each identity is written once. Runs do satisfy that, but no proof needs it.

**The bag relation is inductive, and is proved equal to the correspondence of positions.** A list relation defined only by the correspondence would have made each fold law a separate induction.

**`Bridge` takes its certificates from `Link.Derive`**, as `Coverage` does. Nothing was copied.

## Left open

The comparison for a second computation that depends on the first one's value. Whether two lists with the same members are the same set in the relation used here (it would need a test of equality). Replacing two private lemmas of `Link.Correct` by `merge-least`, which `Bridge` shows to be possible.
