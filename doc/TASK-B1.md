# Task brief: step B1 (the capability record: origin, evidence, reading, refusal reasons)

17 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-81-95.md` §1 ("B1 should make the capability reproducible"), `doc/reports/REPORT-N2.md` §§6–10, and `doc/DESIGN.md` D12, D29, D32, D39, L15, L16, L20, L22

## Goal and scope

Step N2 made `source` a claim over well-typed valuations, under the context `q.ctx`, and requires a typing proof `q.typed`. Four things about how a capability is awarded and reported don't yet match D32 and D39. The first three were confirmed by reading `main` at `09eee4e`; the fourth was run.

1. **Origin of the context.** `statementOf` asks only that a declaration named `q.ctx` exists (`Cleap/Meta/Capability.lean`), and that `q.typed` has the right type. The lifter can decline to emit a context (`emitTypingCtx` returns early). A user declaration with the expected name would then be taken for the generated one.
2. **Evidence in the audit.** A registered result reports one piece of evidence, the pairing theorem, and the axiom profile follows that theorem alone. The typing proof need not occur in it. The reader's `checkedOf` chooses a `CheckedOp` instance by synthesis and drops the instance term.
3. **Reading.** `SourceLevel` is stated over binding answers. A query with a demanded true atom cuts there, and a binding proof about that cut must not certify the joint result. `answersA` repeats the existential of `answersWith` and asks for the search classes.
4. **The axiom walk across a cycle.** `axiomsOf` shares one memo across roots, and a constant met again during its own walk gets an empty placeholder. Its note says the graph is acyclic outside `unsafe` code. An inductive type and its constructors form a cycle. Run on Lean 4.25.0 with a copy of `axiomsOf`:

```lean
axiom bad : Nat
def Tbad : Type := Fin (bad + 1)
def pick (a _b : Type) : Type := a
-- The index type mentions `Tbad`; the constructor's type does not.
inductive A : pick Unit Tbad → Type
  | mk : A ()
-- fresh walks:                A ↦ [bad], A.mk ↦ [bad]   (and `#print axioms A.mk` agrees)
-- one memo, A.mk then A:      [bad], [bad]
-- one memo, A then A.mk:      A ↦ [bad], A.mk ↦ []      (wrong)
```

No wrong report is known in the repository. The typing predicates of step N2d (`T.L.TY`) are the first generated inductive cycles the audit walks.

Parts, in stop order:

- **B1.0** Pin the four findings as tests.
- **B1.1** The audit's walk: one dependency set per cycle.
- **B1.2** The capability record, with the origin of the context.
- **B1.3** All evidence in the audit of a capability.
- **B1.4** The reading chosen by the query; `answersA` as an instance of `answersWith`.
- **B1.5** Refusal reasons beside refusal keys.

Two tasks can run beside this one:

- `doc/TASK-K2.md` edits `KicsLean/SolverProgress.lean`, `BranchDelivery.lean`, `BranchPrune.lean`, `BranchPar.lean` and the solver tests, and adds modules under `Cleap/Bridge/` for the V2 record;
- `doc/TASK-P1.md` follows this step. It edits the typing modules and restores two rows of `Cleap/Bridge/Capability.lean`. Don't start it before B1.2 is merged.

You may edit `Cleap/Meta/Capability.lean`, `Audit.lean`, `Lift.lean`, `Typing.lean`, `Ext.lean`, `Cleap/Bridge/Statement.lean`, `Extract.lean`, `Capability.lean`, `KicsLean/Answers.lean`, `AtomGuard.lean`, `BranchSearch.lean`, and their tests. B1.5 changes the type of the `refused` field: K2 reads that field in `BranchPrune.lean` and `BranchPar.lean`, so land B1.5 as its own PR and tell the K2 thread.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| R1 | The record | One entry per query in an environment extension: the declaration, the generated context (or the reason there is none), the extracted source term, the reading, the encoding, the program, and for each capability the declarations used as evidence. `statementOf` and the capability report read it. |
| R2 | Origin | The lifter writes the association of query and context when it emits the context. `source` consults that entry. A declaration that only has the name `q.ctx` is refused, with a message that says the generator declined and why. |
| R3 | A hand-proved context | Allowed as a separate, named route: the user registers a context with a proof that it is the context of the program (state what that means; a reconstruction theorem), and the record says the context was supplied. It is reported apart from a generated one. If this can't be stated simply, leave the route out and say so. |
| R4 | Evidence | The evidence of `source` is at least: the pairing theorem, `q.typed`, the conservation theorem when the route `SourceLevel.of_raw` was used, the `Faithful` instance, and every `CheckedOp` instance the reader chose. The axiom profile of a capability is the union over all of them. |
| R5 | Reading | The reading is a function of the query: joint when its lifted program can post an atom, binding otherwise. The generator knows which (it emits the guards). `source` is stated over that reading. A binding statement for a joint query is refused, with a message. |
| R6 | The joint relation | A joint interpretation `semA` is made available without `Agrees`, `Completes` and the other search classes, and `answersA` becomes `answersWith` at it. The executable instance is proved to agree. Existing statements keep their names. |
| R7 | The raw route | `SourceLevel.of_raw` with the exact conservation theorem stays an accepted proof of a binding `source`. It gives no joint pairing. |
| R8 | The walk | Results computed while a placeholder was read are not cached as final. Either share one dependency set across each strongly connected component, or cache only the root of a walk that met no placeholder. Choose the simpler one that passes Q1. |
| R9 | Refusals | A refusal carries a reason beside its key: a key clash (two payloads), a dead field (an ID under a constructor that has no such field), or a wrong type (a non-number operand). The reason is decided where the probe is refused, before it is dropped. `exhaustive` still requires no refusal. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| Q1 | For every constant of a generated group with a cycle (each `T.L.TY` and its constructors, and the example above), the memoised axioms equal a fresh walk's, in both visiting orders. As a CI check over the generated declarations, and a kernel-independent test on the example | Required |
| Q2 | `answersA S P v ↔ answersWith semA S P v` by `Iff.rfl` or one unfolding, with `semA` free of the search classes; the executable joint evaluation agrees with it | Required for B1.4 |
| Q3 | For an atom-free program the two readings agree (already `answers_iff_answersA` for numbers and Booleans): restated so that R5's choice can't change the meaning of an atom-free query | Required for B1.4 |
| Q4 | Every refused key in a round's result has exactly one reason, and the three reasons are exclusive | Required for B1.5 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| O1 | A query for which the generator declines a context (`lamQ`), then an unrelated `def lamQ.ctx` and a hand `lamQ.typed` of the expected type | `source` refused; the message names the generator's reason. Before this step it is accepted: pin that first, or pin why it is not |
| O2 | A hand-written proof of the fixed statement `q.typed` for a query whose context was generated | Accepted, and listed as evidence |
| E1 | A registered `source` whose pairing is axiom-free and whose typing proof is deliberately proved with `Classical.choice` (a fixture, outside the audited tree) | The capability's profile is classical. Before this step the report shows the pairing's profile only |
| E2 | A checked conditional read through a `CheckedOp` instance | The instance appears in the evidence of every capability that used the extracted term |
| G1 | A query guarded by a demanded false atom, with its binding pairing (both sides are empty: the binding reading cuts at the atom, and the source observes nothing) | Registration as `source` refused: the query's reading is joint, and a cut is not a failure. With a true atom the binding statement is false, so only this case can be registered wrongly today: pin that it is accepted before the change |
| G2 | The same query with its joint pairing | Accepted; the report shows the reading |
| G3 | An atom-free query | Reading binding; statement and report unchanged from today |
| F1 | Controls `b3_other` (clash), `b10_dead` (dead field), and an atom over a Boolean-typed ID | Each reports its key with the matching reason |
| A1 | The example of this brief, both orders | Equal to fresh walks |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned. Any pin that moves because of R8 is listed in the report with the constant and the axiom gained.
- [ ] B1.0: O1, E1, G1, A1 pinned as they behave today. B1.1: Q1, A1.
- [ ] B1.2: O1, O2. B1.3: E1, E2. B1.4: Q2, Q3, G1–G3. B1.5: Q4, F1.
- [ ] The nine registered results keep their status (seven `source`, two `sourceRaw`), each with its record.
- [ ] `doc/TRACE.md` gains section 45. `doc/reports/REPORT-B1.md` is added.

## Out of scope

- Typing of pair scrutinees and product roots (`doc/TASK-P1.md`).
- Registering V2's joint pairings one by one; G2 registers one, as the test of the mechanism.
- A public runner beyond what F1 and the capability report show.
- A verified reader.

## What to report back

In `doc/reports/REPORT-B1.md`: the status of each criterion and theorem; **design findings** against D32, D39, D29 and R1–R9, with evidence (this matters most). In particular: whether any audit pin moved under R8, and what that says about past reports; whether R3 has a simple statement; whether the reading should be a property of the query or of each capability; what else the report should count as evidence; and which refusal reasons a client can act on. Don't edit `doc/DESIGN.md`; propose changes in the report.
