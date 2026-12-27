# Report: step CA25Q (paths and evidence in the compressed store)

26 December 2026 · Claude for Timothy Barbour · Brief CA25Q in `doc/TASK-AGDA-CA25.md` (PR 927) · Trace [`doc/trace/CA25Q.md`](../trace/CA25Q.md) · Base `89dd143eadc037bc80fc0351739eb2619116ef57`, the first main used here with CA24D (PR 900) · Sources [`agda/clients/CA25Q/`](../../agda/clients/CA25Q), [`agda/ca25q/`](../../agda/ca25q), [`agda/test/refused/CA25Q/`](../../agda/test/refused/CA25Q)

## 1. Answer

**CA24D's result holds on compressed paths, for single transitions too.** The labelled notes of a session, on either store, are the projection of one trace of source derivations. The store isn't in that trace.

**Within one compiled program, a bounded comparison by paths is one by evidence.** Two places may have different stores, first limits and requests. Their labelled notes for q transitions are equal just if their evidence is. Then no caller with that budget sees a difference. Otherwise there is a least budget with other evidence, and one page of the labelled search shows it.

**Between two compiled forms, compare the evidence of the answers, and neither paths nor budgets.** If both forms list the source evidence in one order, two places after equally many answers go on with the same evidence, whatever the stores and budgets. For the form that makes each choice twice this order is proved to be the same.

## 2. What is proved

For every certified program (`Linked`), first limit, list of requests and number of transitions, on either store.

| Statement | Name |
| --- | --- |
| The labelled notes are the evidence, projected to paths with values, and the plain notes are its values | `Compressed.labelled-notes`, `plain-notes` |
| No other evidence has these notes | `evidence-only` |
| Its answers go on in the source evidence where the requests ended | `goes-on` |
| One program, two places: the same labelled notes just if the same evidence | `same-evidence`, `same-labels` |
| Then no caller with budget q sees a difference, with paths or without; and one fixed list of requests is enough to know | `no-caller`, `told-by-steps` |
| Otherwise the least budget with other evidence. One page shows it, and with less no caller sees anything | `first-other-evidence` |
| Two forms with one order of the evidence, after equally many answers: what one notes begins what the other does. Equally many noted answers are the same | `Forms.same-stretch`, `equally-many` |
| If the paths of one form are equal for two origins, so are those of the other | `Forms.kept-apart` |
| The form with each choice made twice has the same evidence in the same order, for every program and first limit | `Doubled.doubled-order` |

## 3. Why raw paths fail between two forms

A path has a side for each choice that the *tree* makes, also for one that was decided before and is only met again. A derivation in the source has nothing of that. So a compiler can lengthen the path without a change to the evidence. In `Controls`, for CA11J's program `draws` after one answer (sides from the last to the first):

| Next answer | Path in the first form | Path with each choice made twice | Evidence |
| --- | --- | --- | --- |
| (2 , 0) | right, right, left | right, right, right, right, left, left | The same |
| (2 , 1) | left, right, left, left | left, left, right, right, left, left, left, left | The same |

**Budgets fail as well.** The extra choices are transitions without an answer. For 3 transitions the first form gives (2 , 0), and the second nothing yet. So also plain notes for one budget differ, though the answers and their evidence agree.

## 4. Controls

- **Equal returns, on two stores.** The compressed store stands before the second answer of `draws` and the list before the fourth. Both give (2 , 0) next. The plain notes are equal, the paths differ, and so does the evidence (`other-evidence`).
- **Silent decisions.** The notes of the first form have two transitions without an answer, then an answer, five more, and an answer (`first-form`).
- **One place** reached with other requests on the other store has equal labelled notes (`one-place`).
- **Two forms,** one on each store: the same two origins (`same-answers`), and other paths (`other-paths`).

Refused files: equal values taken for equal origins; two forms compared for one budget; two forms compared by paths.

## 5. Limits

- **That two forms have one order of the evidence is an assumption of `same-stretch`.** It is proved for the doubled form. It isn't claimed for every pair of certified trees of one source: a certificate fixes which derivations there are, and not where they stand. Without it, each form still keeps the same origins apart.
- How many more transitions another form needs isn't bounded here.
- The labelled tree is a specification. Nothing was compiled or timed.

## 6. Recommendation

1. A tool that compares places of *one* compiled program may use the paths, on either store.
2. A tool that compares *two* compiled forms should align them by the number of answers, and compare source derivations.
3. A new compiled form should come with a proof like `doubled-order`, if its pages are to be compared with those of the old one.

No decision is needed.

## 7. A note on checking time

With `evidence-of` transparent, Agda needed more than 15 GB for `Forms`, because it compared two long proofs by unfolding them. It is opaque now, and all four modules check in seconds.

## 8. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca25q/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base 89dd143eadc037bc80fc0351739eb2619116ef57`
- `CLEAP_AGDA_BASE=89dd143eadc037bc80fc0351739eb2619116ef57 agda/scripts/check.sh` (its parts ran in CI only)

Trusted is Agda with its machine arithmetic.
