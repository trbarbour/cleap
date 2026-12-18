# Task brief: step B3 (certification and coverage as two registered statements)

18 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-V3-S4-P2.md` §1 ("Demand, branching and capability registration") and §3 ("Ownership and diagnostics"), `doc/reports/REPORT-S4.md` (F8, F9), `doc/reports/REPORT-P2.md` (F6), and `doc/DESIGN.md` D32, D39, D41, L15, L20, L22

## Goal and scope

A run makes two public claims (D41). **Certification**: every displayed witness is sound under one valuation that satisfies the branch and gives the instance. **Coverage**: every specified source observation is eventually represented. Step S4 proved both for `t6` as theorems (`t6_streamCert`, `t6_q26`). Neither is a statement the capability record knows.

This step defines the two statements now, and registers them from checked evidence, by hand where the generator has none. Requiring automation before a claim can be registered would work against L22. A solver with no progress law must keep certification.

Parts, in stop order:

- **B3.1** The two fixed statements.
- **B3.2** Registration and report; the combined capability derived.
- **B3.3** The direct exclusion for `t6`.
- **B3.4** One constructor for the typing statement.

Three tasks run beside this one:

- `doc/TASK-S5.md` edits `KicsLean/Derive.lean`, the lifter, `Connect.lean`, `Goodness.lean`, and the walker's rules in `Typing.lean`;
- `doc/TASK-P3.md` edits `Cleap/Std/Prod.lean`, `MonoTac.lean` and `Alts.lean`;
- `doc/TASK-K3.md` edits `KicsLean/RefSolver.lean` and `Cleap/Tests/EmptyLog.lean`.

You may edit `Cleap/Meta/Capability.lean`, `Cleap/Bridge/Statement.lean`, `Capability.lean`, `T6Run.lean`, `Cleap/Meta/Typing.lean` (`fixedTypedStmt` and `typingSource` only), and add tests. Don't change the fixed statements of `source`, `sourceRaw` or `SourceLevelA`, and don't change the status of the nine registered `source` results.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| N1 | Certification | For a query, a context and a run over an indexed schedule: every entry of the witness stream with a witnessed label has one valuation under which its branch holds, its value is an instance, the program has that value at the entry's fuel, and the returned model agrees on the log's columns (the conclusion of `searchIStages_cert`). Stated for every schedule and every list of stages. Its evidence is goodness and typing at every fuel. |
| N2 | Coverage | For a query, its source specification and one observation: from some stage on, every round of the stated schedule has a witnessed candidate whose branch holds under a valuation that gives the observation; or, with stopping, an earlier exhaustive snapshot that covers it. The schedule is a parameter of the statement, with the reference schedule as the registered default; a proved substitute is allowed. |
| N3 | Per observation or for all | Coverage is registered for all observations of the specification (a universally quantified theorem), or for a named finite list. The report says which. A finite table of rounds is not coverage. |
| N4 | The specification | For a scalar query, `source% q`. For an observation of several values, a hand-built specification is allowed and is reported as supplied, with the reader's term shown beside it (as `t6pS` and `t6pS_snd`). |
| N5 | Evidence | Each capability lists the declarations used, and its audit covers them all (D32). Hand evidence and generated evidence are recorded apart and audited alike. |
| N6 | The combined claim | Derived, when both hold for the same query and specification. Not a third statement to prove. |
| N7 | Three kinds of evidence | The report distinguishes a universal theorem, a theorem about one query, and a finite table. A table is never shown as either of the first two. |
| N8 | The typing statement | `statementOf` and `typingSource` use one constructor for the expected typing statement, for both lift arities; or a test proves the two equal. The check against the registered program stays independent. With generation disabled, diagnostic and registration agree. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| M1 | `t6` certified, registered, from generated goodness and typing | Required for B3.2 |
| M2 | `t6` covered for all observations of `t6pS`, registered, with the hand evidence S4 used listed as hand evidence | Required for B3.2 |
| M3 | `e12` certified; its plain answer covered | Required for B3.2 |
| M4 | **No candidate of `t6`, at any stage of any schedule, holds under a valuation that decodes the first ID to 2 and gives 0.** By soundness of the search and `t6_joint`, as `t6M2_not_covered` does for the mutant | Required for B3.3 |
| M5 | The two constructions of the typing statement agree, for a query and for a parameterised declaration | Required for B3.4 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| W1 | A query with the unknown solver as its schedule's solver | Certified. Coverage refused, with a message that names the missing progress evidence |
| W2 | A query with no pairing | Certified; coverage refused for want of a specification |
| W3 | Coverage offered with a finite table of rounds as its proof | Refused: the statement is universal over late stages |
| W4 | Certification offered for a query that isn't typed | Refused, with the typing source's reason (D39) |
| W5 | `#logic_record t6` | Shows both claims, their evidence split into generated and by hand, and the derived combined claim |
| W6 | A joint query registered as `source` and as covered | The reading is joint in both; the two statements name the same specification |
| W7 | `cleap.typing` off, with and without a hand proof | Diagnostic and registration agree in both cases |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] B3.1: the statements, with W3 and W4 as their negative checks. B3.2: M1–M3, W1, W2, W5, W6.
- [ ] B3.3: M4. B3.4: M5, W7.
- [ ] The registry keeps nine `source` results.
- [ ] `doc/TRACE.md` gains section 58. `doc/reports/REPORT-B3.md` is added.

## Out of scope

- Generating coverage evidence (`doc/TASK-S5.md`). When S5 lands, its results register through this step's statements; say in the report what that needs.
- Capsules and the projection theorem (D36).
- A capability for exhaustion or for refutation.
- Pair-valued results.

## What to report back

In `doc/reports/REPORT-B3.md`: the status of each criterion and theorem; **design findings** against D41, D32 and N1–N8, with evidence (this matters most). In particular: whether coverage should be parameterised by schedule or by a progress law; whether a supplied specification needs more than a label in the report; how the record should show a threshold that depends on the observation; and whether the three kinds of evidence need a field of their own. Don't edit `doc/DESIGN.md`; propose changes in the report.
