# Step CA16E: renaming under binders, checked without the generator (25 December)

Source: [CA16E](../TASK-AGDA-AFTER-559.md#ca16e), started on Tim's word of 25 December. Report [`doc/reports/REPORT-CA16E.md`](../reports/REPORT-CA16E.md). Base `699aec04658327f8d84dddf9de3a7309d8aee0c6` (#559), kept fixed. New files only: `agda/clients/CA16E/`, `agda/test/refused/CA16E/`, `agda/ca16e/`, `agda/caf3/inventory/CA16E.tsv`, the report and this page. No generator, shared example, registry, pin or CI file is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Start with CA13F's six examples | `Spec`'s terms and `CA13F.Binders`, imported unchanged | `Agree`, `Programs` |
| A small typed reference renaming | `Rename`, on every construct of `Exp` | Agda |
| Free of the expansion helper | `Rename` imports `Kics.Base`, `Kics.Bag` and `Meaning.Demand` alone | The imports; `agda/caf2/run.sh roots` counts what it reaches |
| Identity, composition, extension under a binder | `rename-id`, `rename-∘`, `under-binder`; `lift-only` | Agda, for every term |
| Interpretations | `Interpret.renamed`, `permuted≅`; `Agree.values-turned` | Agda, for every term |
| Handwritten terms against declarations with permuted parameters | `Expected.Turned`, `Rotated`; `Programs` | `refl`; refused `OrderForgotten` |
| A bound expression with a further bind | `inside` | `Agree`, `Programs` |
| An unused failing argument | `passed` | `Agree`, `Programs` |
| Asymmetric values that catch a shift | `Mistaken.enough`: 1, 0, 2 for c, t, b | Agda searches the smaller sums |
| Why the older indices must be lifted | `Mistaken.unlifted`, `unlifted-shown` | Agda; refused `OlderNotLifted` |
| An eta-contracted body | `drawn` | `Programs`, in both orders |
| Shared and fresh uses | `oneDraw`, `twoDraws` | `Programs`; refused `DrawnTwice`; fault `redrawn-nested` |
| Theorem and finite checks apart | `Rename`, `Interpret`, `Shared` against `Agree`, `Programs`, `Mistaken` | The report's sections 2 and 3 |
| A minimal regression set | `Regression`, `Mistaken.enough`, `smallest-apart` | Agda; `agda/ca16e/faults.sh` |
| No fixture promoted, registry unchanged | Nothing outside this step's directories | `git diff --stat` |

## Roots

The classes are those of [ARCHITECTURE.md](../ARCHITECTURE.md#agda-audit-classes-and-strictness).

**Verified core**, all eleven modules under `agda/clients/CA16E/`: `Rename`, `Interpret`, `Shared`, `Expected`, `Agree`, `Tests`, `Mistaken`, `Regression`, `Further`, `Rotated`, `Programs`. Each has the header `--safe --cubical-compatible` and is checked with `-W error`. The result of `agda/caf2/run.sh roots` is in the report's section 8.

**Executable support:** none. Nothing is compiled and nothing is timed.

**Outside both classes:** the six refusals, which must fail, and `agda/ca16e/faults.sh`, which works on copies.

## Decisions, and what was rejected

**Renamings as functions on variables.** The shared `Unfold.rename` keeps a tuple of variables. A second implementation in another form is a better witness, and `Shared` proves the two equal.

**A rotation and no exchange.** An exchange is its own inverse and would hide a renaming in the wrong direction.

**Wrong versions share the reference's code but for `lift`.** So a difference comes from the binder and from nothing else.

**Forms and lemmas in separate modules.** `Further` and `Rotated` hold no lemma. A faulty generator can so be asked for every form, and doesn't stop at the first wrong one.

**Both terms and answers.** Terms show more mistakes. Answers are what a client sees, and `redrawn-nested` shows how much they can hide.
