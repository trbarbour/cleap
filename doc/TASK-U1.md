# Task brief: step U1 (the user layer: a number type in the library, names in terms, short messages, a readable graph)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-G3-NEG4-G4-V14-V15-P14-E8.md` (its decisions on V14, item 3), `doc/reports/REPORT-V14.md` (F6), `doc/reports/REPORT-G4.md` (F6), and `doc/DESIGN.md` Q26, L15, L17

## Goal and scope

Two pages now show CLeaP to a reader: `Cleap/Bridge/FirstPage.lean` and `Cleap/Bridge/G4Tutorial.lean`. They show a source term in de Bruijn variables, messages that name internal lemmas, a number type from a test namespace, and a graph stated as a source term with the input substituted. This step fixes what is cheap and generates one thing: the readable form of a graph, as a theorem.

Parts, in stop order:

- **U1.1** The number type in a supported library module.
- **U1.2** A printer with stable names.
- **U1.3** A short message mode.
- **U1.4** A readable graph, generated as an equivalence.
- **U1.5** The two pages rewritten on these.

You may edit the commands' message code, a new library module for the number type, a new printer module, the two pages, and the part of the graph generators that emits statements (additions only). `doc/TASK-G6.md` restructures the graph generators; whichever merges second merges `main` first. Don't change what any existing generated theorem states.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A change that adds generated declarations merges `main` and re-pins `Cleap/Bridge/AuditAll.lean` before review. Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| V1 | The number type | `N` moves to a library module under `Cleap/Std/` (its owner module, with its lift). The test namespace keeps an alias for one round, marked for removal. No client's statement changes. |
| V2 | Names | The printer shows bound variables by the binder names of the skeleton, made unambiguous under shadowing by a stable suffix rule (state the rule). It is a printer: no theorem mentions its output. The full term stays available by an option. |
| V3 | Short mode | The default message of the graph and claims commands shows: the public binders with their types and order, the observation, the schedule assumptions each claim took, and the claims that are missing with the reason. Internal lemma names appear only in the long mode. |
| V4 | The readable graph | For a query whose body is a guard of atoms over the public input and a result built from it, the generator emits `q.graph_iff`: the graph at a decoded input and output is equivalent to a predicate in arithmetic (for `qa`: `1 ≤ k ∧ v = (k, j)`). Both generated claims are also emitted rewritten through it. Outside that fragment: refused by name, and the claims stay over the source term. |
| V5 | Not a normaliser | V4 is a recogniser for one shape with a proof, not a general simplifier of source terms. The report says what the next shape would cost. |
| V6 | Printing the source | Printing the user's source text with its names is a separate project and isn't started. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| G1 | `qa.graph_iff`, generated, equal in statement to G4's hand theorem | Required for U1.4 |
| G2 | The rewritten soundness and coverage for `qa` | Required for U1.4 |
| G3 | The same for one number query of step G3 with an atom | Wanted |

## Tests

| Id | Test |
| --- | --- |
| T1 | A term with a shadowed binder: the printed names are distinct and the same across two runs. |
| T2 | The short messages of both pages, pinned; the long mode, pinned once. |
| T3 | A claim missing for want of leaf progress: the short message names the claim and the fact. |
| T4 | G4's hand `graph_iff` removed or kept as G1's reference only. |
| T5 | A body outside V4's fragment: refused by name, claims unchanged. |

## Acceptance criteria

1. Each page builds alone, imports no test namespace and no comparison proof, and is at most a page.
2. Every newly generated declaration is recorded; registration and injected-failure tests cover the changed commands.
3. Axioms of generated declarations: at most `propext`, `Quot.sound`.

## Out of scope

Syntax changes. A pretty-printer for answers of a run. Renaming namespaces to match modules.

## What to report back

`doc/reports/REPORT-U1.md`: the two pages as a reader sees them, verbatim; what was still awkward; V5's estimate. `doc/TRACE.md` section 126 is reserved.
