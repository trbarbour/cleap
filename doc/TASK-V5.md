# Task brief: step V5 (from one declaration to a proof of the correctness claim its record shows)

18 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-B4-V4.md` (V4, P1 to P3, and its recommended acceptance test), `doc/reports/REPORT-V4.md` (F12, F14, F15, P1 to P3), `doc/reports/REPORT-B4.md` (F4), and `doc/DESIGN.md` D32, D34, D41, L15, L20, L22, Q26

## Goal and scope

Step V4 generates both halves of the pairing for a recursive query against the reader's source term. What a client can do with them is still narrow. Read on `main` at `f5a2459`:

- The four pinned records (`Cleap/Bridge/PairGenReg.lean`) say `sound: not registered`, though `q.snd` is generated. Certification is registered for `call5` only.
- Each route theorem is written by hand for its query. It carries no mathematics of its own, but it is wiring.
- The guard on hand evidence is an allowlist that exempts the route theorem. It doesn't check that the route's body is one application.
- `covered_of_cmpF` and three completeness rules live in an examples module (`S5Guard.lean`), and the scalar form of `sound_of_snd` that returns `SourceSound` lives in a test module (`B4Tests.lean`). A fresh client can't import the framework without importing queries.
- Both halves are emitted or neither, and `q.natOnly` is emitted with completeness though only coverage needs it.

This step finishes the route. **From one declaration, a client gets a Lean proof of exactly the correctness claim its record shows, with no lemma about the query written by hand, and then no wiring written by hand.**

Parts, in stop order:

- **V5.0** Pin today's state.
- **V5.1** The framework below the examples.
- **V5.2** Independent emission.
- **V5.3** The bridge theorems.
- **V5.4** Registration generated.
- **V5.5** The acceptance test in a fresh client module.

Four tasks run beside this one:

- `doc/TASK-B5.md` edits `Cleap/Bridge/Statement.lean` and `Cleap/Meta/Capability.lean`, and owns the assembly of `Correct` and the record's counts;
- `doc/TASK-V6.md` adds a rule module under `Cleap/Bridge/` and touches the emitter only in its last part, after this step has merged;
- `doc/TASK-S7.md` edits the branch search and the store under `KicsLean/`;
- `doc/TASK-P5.md` edits `Cleap/Std/`.

You may edit `Cleap/Meta/PairGen.lean`, `PairTarget.lean`, `Cleap/Bridge/PairGenRules.lean`, `PairGenReg.lean`, move declarations out of `S5Guard.lean` and `B4Tests.lean` into framework modules (the old modules import the new and keep their tests), add modules and tests. Don't change the statements of `Certified`, `Covered`, `SourceSound`, `Correct`, `CmpF`, `Snd` or `covered_of_cmpF`. If B5's assembler has landed when you reach V5.4, build `Correct` through it; otherwise build the term directly and say so.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| J1 | Emission | Three requests: both halves (as today, all or nothing), soundness alone, completeness alone. Each is atomic. A diagnostic form emits nothing and reports which halves are available, with the first refusal of each. |
| J2 | What is shared | The validated target, the root assignment and the equality with the lifted term. A second request reuses them after checking their types and definitions against the present declaration. Comparison against another source (`from`) stays free of side effects. |
| J3 | `natOnly` | Emitted by the route that consumes it, coverage. Soundness has no such premise and must not wait for it. |
| J4 | Three bridges, independent | Source soundness from `q.snd`, goodness and typing. Coverage from `q.cmpF` and the five discovery families. Certification from goodness and typing. None takes another's evidence. |
| J5 | The pairing statement | `SourceLevelA` from `paired_ofF`, transported through the actual lift, its `toRef` semantics and the registered encoding. It is the joint relation. The binding reading is reached only through the agreement theorem, where that is proved; raw coherent answers aren't reached at all. No signature may identify the three relations. |
| J6 | Registration | Generated: each registered theorem is an application the generator builds from checked arguments, so its shape is known by construction. The allowlist guard goes; a test inspects the shape. The hand registrations of the four queries are removed (their theorems stay as regressions), so no record depends on import order. |
| J7 | The metric | Four counts, apart: generated premises; reusable proved dependencies; query lemmas by hand; registration by hand. A library theorem by hand is never counted as generated. The acceptance figure is zero for the third and the fourth. Count them in a test of this step; the record's display belongs to B5. |
| J8 | A failure in the shared translation | Blocks both halves, and is reported once, as such. An ignored unification under the present zero-body rule shows nothing about support for unification; the diagnostic says so. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| G1 | In a framework module: `SourceSound S e scalarView P.run` from `q.snd`, goodness and typing, for the lifted numbers | Required for V5.3 |
| G2 | `q.sound`, `q.certified`, `q.covered` and `q.correct : Correct q.ctx defaultSchedule (source% q) scalarView q.L`, generated and registered, for `call5`, `call6`, `call6U` and `predQ` | Required for V5.4 |
| G3 | `SourceLevelA` for `call5` through J5's bridge, with the reading named in its statement | Required for V5.3 |
| G4 | For `caseRec` (outside completeness today): `caseRec.snd` alone, and `sound` registered; `covered` absent, with the refusal named | Required for V5.2 |
| G5 | For `call5M` against `call5`'s source: no half is emitted in any mode, and nothing is left behind | Required, pinned |
| G6 | The fresh query of V5.5: `q.correct`, with its type stated in an `example` and its axioms pinned | Required for V5.5 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| I1 | The four records before the step | Pinned as they are: three without certification, four without soundness |
| I2 | A module that imports the framework and no query | Builds; `covered_of_cmpF`, the completeness rules and G1 are in scope |
| I3 | A second request after the declaration's body was changed in a copy | The shared target is rechecked and refused, not reused |
| I4 | The fresh client module: a recursion defined there, and a query over it whose observations need unbounded fuel (six times a free number will do) | `q.correct` with no `type_of%` of an earlier proof and no hand lemma; the four counts are (n, n, 0, 0) |
| I5 | The same query with soundness alone requested | `sound` registered; no `cmpF`, no `natOnly`, no coverage; the record says so |
| I6 | The shape of every generated registration | One application of the bridge theorem to generated arguments |
| I7 | Axioms of G2 and G6, typing included | No classical axiom; pinned |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned; new modules on the migration list.
- [ ] V5.0: I1. V5.1: I2. V5.2: G4, G5, I3, I5. V5.3: G1, G3.
- [ ] V5.4: G2, I6, I7. V5.5: G6, I4.
- [ ] No record of the four queries depends on the order of imports.
- [ ] `doc/TRACE.md` gains section 68. `doc/reports/REPORT-V5.md` is added.

## Out of scope

- A case whose branches recur (`doc/TASK-V6.md`).
- A supplied view; partial views and the transfer to the reader's relation (`doc/TASK-B5.md`).
- The open forms for a declaration with parameters. They stay deferred until one is verified apart from its callers.
- The translation as a Lean function with a theorem about a fragment (Q26).

## What to report back

In `doc/reports/REPORT-V5.md`: the status of each criterion and theorem; **design findings** against D32, D34, D41, Q26 and J1–J8, with evidence (this matters most). In particular: what the fresh client had to import, and what that says about the layering; whether soundness alone reached queries completeness refuses, and which; what stood between the generated evidence and `Correct`; whether the binding reading could be reached for any of the four; and what a theorem about a fragment would reuse from this step. Don't edit `doc/DESIGN.md`; propose changes in the report.
