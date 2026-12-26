# Step CA23N: symmetry of the answer relation (26 December)

Source: `doc/TASK-AGDA-CA23.md`, CA23N (PR 813), and Tim's request of 26 December, 09:34 UTC. Starting commit `ebae456899639f7dd39a180768dd92b1036548c9`. Report `doc/reports/REPORT-CA23N.md`. New files only, under `agda/clients/CA23N/`, `agda/test/refused/CA23N/` and `agda/ca23n/`, with their lines in `agda/caf3/inventory/CA23N.tsv`. Shared modules, earlier studies, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| An explicit involution | `Line.swap`, `swap-twice`, `exchanged-twice` | Agda, for all inputs |
| A symmetric two-draw example in the landed vocabulary | `Query.adding`, generated on CA11H's registry; `Query.certified` | Agda |
| Equivariance of the complete ordered list, with the action on positions | `Right.equivariant`, `Line.at-position` | The same |
| Failure of the literal order | `Controls.literal-wrong`; refused `SameOrder` | Agda; Agda's error |
| Two exchanged solutions and no fixed one | `Controls.couple` | `refl` |
| Why an invariant choice of one witness is impossible | `Choice.no-fixed-answer`, `no-fair-pick`, `no-fair-choice`; refused `FairPick` | Agda, for every odd target |
| Finite fuel separately | `equivariant` has no condition on the fuel; `Controls.middle-lost`, `no-fixed-left`, `page-wrong` | The same |
| Which of supply, order, query and tuple must transform | Report, section 3; `Controls.request-wrong`, `tuple-wrong`, `literal-wrong`, `supply-wrong`; `Right.other-draw-first` | The same |
| An asymmetric input | `Controls.asymmetric`; refused `SameBounds` | The same |
| A symmetric instance with a fixed solution | `Controls.with-middle`, `Choice.middle` | The same |
| A consequence for a first-answer API | `Choice.first-is-last`, `same-from-both-ends`; `Controls.first-wrong`, `unordered-wrong` | The same |
| No dependency on an architecture PR | The imports, all on the base | Agda |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA23N/{Query,Closed,Line,Order,Right,Choice,Controls}` | Verified core | None |
| `test/refused/CA23N/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**A new query, `x + y`.** The landed payment queries weigh the two draws differently, so they have no such symmetry. The new one uses only landed functions.

**The bounds take part in the action.** With equal bounds alone the query would transform into itself, and the study couldn't tell whether the request has to change.

**Equality of lists, not only a permutation.** The reversal is proved as an equation, and the action on positions follows from it. A permutation alone would hide that the direction is the whole difference.

**The impossibility assumes as little as possible.** `no-fair-choice` asks for independence of the direction of reading, not of every reordering. A weaker assumption makes a stronger theorem.

**Both programs share one proof of the closed form,** over the number that is drawn first.

## Left open

The class of guards for which the list is reversed. Groups with more than one exchange, such as three draws.
