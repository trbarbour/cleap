# Step CA14E: a pair binder beneath a live outer binder (25 December)

Source: [CA14E](../TASK-AGDA-AFTER-528.md#ca14e) (PR 555), and [the review](../REVIEW-AGDA-THROUGH-553.md). Report [`doc/reports/REPORT-CA14E.md`](../reports/REPORT-CA14E.md). Fixed baseline `996a0f864889a10246d14cf66635b5794161bcb6`. New files only: `agda/clients/CA14E/`, `agda/test/refused/CA14E/`, `agda/caf3/inventory/CA14E.tsv`, the report and this page.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A guard consuming a pair of draws in a scope whose outer value has the fields' type | `Programs.matched` and the programs of its section 5 | Lifted by the generator; `Trˢ` by `refl` on its equations |
| CA12G used locally | `Scope.Scoped`, with `Matchᴾ` at the bottom; `Link.Trˢ`, with `Trᴾ` | Agda |
| Independent sources, as in CA12H | `Expected`, which imports the source language alone | `by-hand`, `arms` |
| Indices and meaning fixed by hand | `Expected`, sections 1 and 2 | `numbers-tell`; the `-tallies` |
| Both field positions | `matched`, `matchedSecond`, `second` | `Cases`, sections 1 to 3; refused `FieldsSwapped` |
| A reference beyond the two new bindings | `outer`, and `matched-beneath-two` for a second binder | Refused `OuterUnshifted` |
| A repeated field | `twiceFirst`, `twiceBack` | `redraw-unseen`, `redraw-seen` |
| A second guard demanding only the constructor | `keep` | `keepHollowˡ`, `keepNoPairˡ` |
| Local correspondence with final decisions | `Link.Observedˢ`, `Demandedˢ`, `closedˢ`, `closed-labelsˢ`, `field-labels` | Agda; `matched-labels`; `called-ends` for an open term |
| Unequal values | The programs of `Cases`, section 5 | `numbers-tell` |
| Swapped fields, an unshifted outer variable | `Expected.matchedSecond`, `unshifted`, `shifted-once` | `numbers-tell`, `coins-tell` |
| A failing pair against failing fields | `matchedNoPair`, `keepNoPair`, `matchedHollow`, `keepHollow` | `Cases`, section 4; refused `PairLeftOut` |
| An ignored choice | `keep`, `second` | `keepApartˡ`, `secondApartˡ`; refused `IgnoredOuter` |
| Which tests separate shared from fresh draws | Report, section 5 | The `-tallies`; refused `SharedForFresh` |
| The missing narrowing obligation | `Narrow.Obligation`; met locally by `for-the-match`, `for-the-scope` | Agda; what remains is in the report, section 4 |
| `Exp`, the generator and the refusal unchanged | No shared file is edited | `git diff`; `MatchOnPair` in `agda/scripts/check.sh` |

## Audit record

| Path | Class | Reachable builtins and reason |
| --- | --- | --- |
| `clients/CA14E/{Expected,Scope,Narrow}.agda` | Checked core, `--safe --cubical-compatible`, warnings fatal | Basic data (`Bool`, `Nat`, `List`, `Maybe`, `Sigma`, `Unit`, `Equality`) |
| `clients/CA14E/{Link,Programs,Cases}.agda` | Checked core, the same options | Also `Reflection` with `Char`, `String`, `Float`, `Int`, `Word`, through the generator and `derive`. Agda checks again what reflection makes |
| `test/refused/CA14E/*.agda` (five) | Refusals, each with an accepted twin above the wrong line | Must not check |

No postulates, holes, executable support or `Strict`, and no exclusions. The gate was activated after the baseline, so `agda/caf3/inventory/CA14E.tsv` holds this step's own lines, as the brief allows.

## Decisions, and what was rejected

**Binders above a match, and not a second `Exp`.** The brief asks for a match beneath a live binder. A list of binders with the match at the bottom is the least that has it, and every proof is one induction. A general language would repeat ten modules and come close to extending `Exp`.

**The rule of `bindᵉ` repeated, and not a new one.** So a difference from the shared language can be only in the match.

**`Findsˢ` for every larger environment.** CA12G's `Means.derived` gives a derivation only in the environment that is exactly demanded. A binder needs it where the variable has been evaluated further. The induction carries the stronger form, as `Link.Finds` does. Narrowing would be another way.

**Narrowing proved, though the brief asks only that it be stated.** The proof is short, and it shows that the statement is the right one.

**A guard as a record over the places of its variables.** The same guard stands beneath one and two binders. That its instance is the term written by hand is checked (`arms`).

**Subtraction from CA11H, which has landed**, with its certificate `minusᵗ`. Nothing from CA13, CA11J's later changes or another CA14 task is used.

## Left open

The clause in `Meaning.Narrow`. Nesting, and a match inside another construct. A term proposed by `certify`. Order of answers.
