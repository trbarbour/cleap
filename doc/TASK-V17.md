# Task brief: step V17 (what identifies a use: renaming, permutation, and a link from the lifted body)

20 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-R1-A1-G5-G6-V16-P15-E9-U1.md` (its section 4, on V16), `doc/reports/REPORT-V16.md`, and `doc/DESIGN.md` Q25

## Goal and scope

Step V16 emits summaries with the lift and compares them with the walker's. The comparison (`sameUses`) erases identities. Three claims are easy to run together here: that two constructions have equal results, that the sites they expose are included in a summary, and that the summary records the construction's history. This step keeps them apart and strengthens the third.

Parts, in stop order:

- **V17.1** Comparison up to a consistent renaming of identities.
- **V17.2** Invariance under reordering, as a permutation.
- **V17.3** A fresh supply per application against a fixed captured supply.
- **V17.4** A checked link from the lifted body to the record consumed.
- **V17.5** What the production refusals still guard, listed.

You may edit `Cleap/Bridge/Regions.lean`, `Cleap/Bridge/V10Tests.lean`, the emission command and the lifter where it emits. No other brief edits these.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** Follow the integration rules of `doc/CHECKS.md` (20 December): `AuditAll` no longer pins totals, and a PR merges `main` only for a textual conflict or a need, not before review. Every command that emits a declaration has a registration test and an injected-failure test with a retry (step E9). Do not edit `doc/DESIGN.md`.

## What was checked before this brief

On Lean 4.25.0 at `6465d2f`, by `decide`:

```lean
example : sameUses
    [{ ident := [0], path := [0], kind := .alloc }, { ident := [0, 0], path := [1], kind := .alloc }]
    [{ ident := [0], path := [0], kind := .alloc }, { ident := [1],    path := [1], kind := .alloc }] = true
```

In the first list the second identity extends the first; in the second list they are unrelated. `sameUses` accepts the pair.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| R1 | Three claims | *Equal outputs* (`mutConst_eq_addTwo` shows this can hold with different histories). *Inclusion of exposed sites* (`ConformsRef`, which allows overcoverage). *Exact construction history*. Each has its own check and name; the report and doc comments never use one as evidence for another. |
| R2 | Renaming | Two summaries agree in history when there is a bijection of identities under which paths and kinds agree **and** the prefix relation between identities, repeated references to one identity, and links to origins are preserved. `sameUses` stays as the coarse comparison, renamed or documented as multiset-only. |
| R3 | Where it matters | For a flat list of fresh, independent identities the multiset comparison is sufficient up to renaming: a lemma says so, with that premise. Elsewhere R2's check is used. |
| R4 | Permutation | Reordering independent entries of a validated table gives `List.Perm` of the projected ownership edges, and folded root uses equal by region and identity under the same renaming. Valid parent references are a premise: `ownRel` maps a failed lookup and a missing parent both to `none`. |
| R5 | Supplies | A lifted function receives a fresh supply at each application. A hand-written level may capture a fixed one. The emitted record says which. This isn't generalised to ordinary captured data, which can carry shared choices; a test shows a captured value with a shared choice. |
| R6 | The link | For the supported shapes: a checked statement that the record consumed by the region checks is the record of the actual lifted body, with higher-order arguments, partial application and membership of a recursive group covered. An equation where it holds, a conformance proof otherwise, and the report says which case got which. |
| R7 | Production checks | `sharedRecSupply`'s checks and `recCallFault` stay. They are retired only for a shape where R6 is proved and the two regressions of V16 are caught by it; the report lists what each still guards. |
| R8 | An absent record | Means the provenance this route needs isn't available. Messages say that; none says the program is wrong. |
| R9 | Conformance | `ConformsRef` is for unary reference functions on lifted numbers. It is generalised by argument and result shape only where a test needs it. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| L1 | R2's relation is an equivalence; it implies `sameUses`; R3's converse under its premise | Required for V17.1 |
| L2 | R4 | Required for V17.2 |
| L3 | R6, for V15's and V16's fixtures | Required for V17.4 |

## Tests

| Id | Test |
| --- | --- |
| T1 | The two lists above: `sameUses` accepts, R2's check refuses. |
| T2 | Emission against the walker under R2, on every body V16 compared: equal up to renaming, or each difference explained. |
| T3 | The same lifted value applied twice: two fresh supplies. A hand level with a captured supply applied twice: one. A captured value that carries a shared choice: shared (R5). |
| T4 | A table with an invalid parent reference: R4's premise fails; the permutation theorem isn't applied. |
| T5 | A record of another, well-formed lifted body substituted: R6 fails. V16's two regressions (exchanged captures, `mutConst`): caught by R6. |
| T6 | V13's, V15's and V16's tests, unchanged statements. |

## Acceptance criteria

1. No statement of V13, V15 or V16 is weakened.
2. The walker stays a test instrument; its unsupported cases are listed in its doc comment.
3. Axioms unchanged.

## Out of scope

Two recursive calls in the model. Using emitted origins in the keys walk. Retiring a production check without R6 for its shape.

## What to report back

`doc/reports/REPORT-V17.md`. Design findings matter most: where the multiset comparison had been hiding a difference; which shapes got an equation and which a conformance proof; what retiring `sharedRecSupply` still needs. The trace entry is `doc/trace/V17.md` (it replaces the reservation of TRACE section 137; `doc/CHECKS.md`, integration rules).
