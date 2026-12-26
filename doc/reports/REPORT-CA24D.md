# Report: step CA24D (origin labels and source evidence)

26 December 2026 · Claude for Timothy Barbour · Brief CA24D in `doc/TASK-AGDA-CA24.md` (PR 866) · Trace [`doc/trace/CA24D.md`](../trace/CA24D.md) · Base `01be3ec847ba15075c2f918e327ed5881e20bc81` · Sources [`agda/clients/CA24D/`](../../agda/clients/CA24D), [`agda/test/refused/CA24D/`](../../agda/test/refused/CA24D)

## 1. Answer

**The path beside an answer is a projection of the answer's source evidence.** CA23C labels each answer of a tree with the path to it. CA11J's certificate gives each answer a derivation in the source program. For every certified program, with either store, the path is a function of that derivation.

**Different paths do mean different evidence, within one compiled program.** Equal paths also mean the same evidence. So this projection loses no distinction between answers.

**Across two compiled forms, paths can't be compared.** A compiler may make a choice twice. Then the same source derivation has another path. Compare the evidence instead.

## 2. What is proved

For any certified program p, first limit and requests:

| Statement | Name |
| --- | --- |
| The path of a source derivation, and that no two derivations share one | `Projection.path-of`, `path-once` |
| Each page of the labelled search, with either store, has the paths of what the certificate reads, position by position. This includes a page that goes on from an earlier one | `Pages.first-page`, `next-page` |
| Without the paths, each page is the plain one | `Pages.erased-page` |
| Two answers of a session with the same path are the same answer | `Pages.one-place` |
| CA23C's labelled notes, after any requests, are the projection of notes with a source derivation at each answer, and of no others | `Notes.evidence`, `evidence-once` |
| The answers in those notes go on in the source evidence where the requests ended | `Notes.stretch` |

The notes are those of the search on the list, as in CA23C. The pages are proved for both stores.

## 3. Two occurrences that values can't distinguish

`draws` is CA11J's program that finds (2, 0) three times. After one answer and two silent transitions the next one is (2, 0). After three answers it is (2, 0) again. The plain notes of the next transition are equal (`Controls.same-answer`). The paths are right-right-left and right-right-left-left, the last side first (`other-label`), and the certificate's derivations differ (`other-evidence`). No function of the value can give the path (`no-function`).

## 4. What a compiler may add

| Extra branch | Effect | Name |
| --- | --- | --- |
| A choice met again | The evidence is the same and the path is longer. This holds for any certified program with each choice made twice | `Compiled.repeated`, `Controls.other-paths` |
| The same, in generated code | `triangle` uses a drawn number twice. At bound 1 its answers have 1, 2 and 2 choices, and paths of 2, 3 and 3 sides | `Controls.longer` |
| A choice of no use, with an answer on both sides for one source derivation | Such a tree can't be certified | `Compiled.apart-in-source`, `idle-choice` |
| A side that an earlier choice ruled out | It has a path and no evidence, and isn't noted | `Controls.never`, `no-evidence` |

**So the claim is restricted twice.** It is about answers that a search gave, and not about every leaf of the labelled tree. And it is about one compiled program. A path is no list of source choices either, since it can have the same choice several times.

## 5. Controls

Three refused files, each with an accepted twin:

- `OnePath`: the two places of section 3, for a reader of paths.
- `Exchanged`: a page with two paths exchanged. The values are right, so only the paths show it.
- `OtherForm`: the paths of one derivation in two compiled forms.

## 6. Limits

- The path says neither what was demanded nor which choices were new. The derivation has the first.
- Notes on compressed paths aren't treated here. Its pages are.
- A client who wants the evidence itself has CA19I's `origin`. The labelled tree is a specification: it wasn't compiled, and nothing was timed.

No decision is needed. The proofs suggest one rule for later work: to compare answers of two compiled programs, compare source derivations and never paths.

## 7. Reproducing this

- `agda/caf2/run.sh roots $(cat agda/ca24d/roots.txt)`
- `python3 agda/caf3/gate.py inventory --base 01be3ec847ba15075c2f918e327ed5881e20bc81`
- `CLEAP_AGDA_BASE=01be3ec847ba15075c2f918e327ed5881e20bc81 agda/scripts/check.sh` (its parts ran in CI only)

Trusted is Agda with its machine arithmetic.
