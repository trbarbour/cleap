# Task brief: step B8 (the claims command consumes a registered joint source theorem)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-NEG2-S10-V9-V10-E5-P10-P11.md` (its section on the milestone, and step 1 of its order), `doc/reports/REPORT-P11.md` (F6 to F8), and `doc/DESIGN.md` D41, Q26

## Goal and scope

Step P11 proved the milestone query `qa` correct, and its client wrote four things by hand: the joint source theorem `qa_sourceA`, and the declarations `qa_sound`, `qa_covered` and the join. The last three are one-line applications of theorems that already exist (`SourceSound.of_sourceLevelA`, `Covered.of_sourceLevelA`, `Correct.of_claims`). The claims command can't write them, because `elabLogicDeriveClaims` (`Cleap/Meta/PairGen.lean`) looks for the scalar capabilities `q.snd`, `q.cmpF` and `q.natOnly` by name.

This step makes the command route by capability. It does **not** generate the joint source theorem; that is step V11, which starts when this one has merged. The order is deliberate: the route is proved with a hand proof as its input before anything generates that input.

Parts, in stop order:

- **B8.0** What the command resolves today, as pinned messages.
- **B8.1** The route from a registered joint source theorem.
- **B8.2** A fresh client that registers only the hand proof.
- **B8.3** Refusals.
- **B8.4** The registration fixture and the audit.

`doc/TASK-P12.md`, `doc/TASK-S11.md`, `doc/TASK-G1.md`, `doc/TASK-V12.md` and `doc/TASK-E6.md` may be running. You may edit `Cleap/Meta/PairGen.lean`, `Cleap/Meta/Capability.lean` (the claims part only), a new client module under `Cleap/Bridge/`, and the fixtures of step E5 for this command. P12 edits `Cleap/Meta/Keys.lean`, `Cleap/Meta/Legal.lean` and `Cleap/Meta/Connect.lean`; E6 edits `Audit/`. Don't edit those.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A change that adds generated declarations merges `main` and re-pins `Cleap/Bridge/AuditAll.lean` before review. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

By reading the code at `b87b655`: the command refers to `snd`, `cmpF` and `natOnly`; `qa_sourceA` is registered with `attribute [logic_capability qa source]`; `CandCovers` (`Cleap/Bridge/Statement.lean`) asks for a witnessed label, a branch that holds and an instance that gives the observation, and doesn't ask that the valuation realise the label's model.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| C1 | What the command asks for | The active registration of a joint source theorem for the query (`source` capability). No theorem name is assumed. |
| C2 | What it checks before emitting | That the registered theorem's statement is `SourceLevelA` at the query's own context, reading, encoding and program, with the instances the query's evidence selected. A mismatch in any of the five is a refusal that names which. **Amended after `doc/REVIEW-S11-V12-G1-P12-E6.md`:** the registration is a lookup. The command reconstructs the proposition it expects from the query and compares the registered theorem's statement with it by definitional equality; the five named checks are kept for the diagnostics. The provenance check covers the selected implementation. No second copy of the proposition is stored. |
| C3 | Routes kept | The scalar routes (`q.snd`; `q.cmpF` with `q.natOnly`) stay, for partial evidence. Where both a joint theorem and scalar capabilities are registered, the joint route is used and the record says so. A pair root owes no numbers-only premise. |
| C4 | Emitted names | As the scalar routes emit them: `q.sound`, `q.covered_at.<full schedule name>`, `q.correct_at.<full schedule name>`. Certification through `Certified.of_good_typed`. |
| C5 | Repetition | Running the command twice for one schedule is a no-op with a message; for a second schedule it emits that schedule's declarations and leaves the first's alone. |
| C6 | Supplied specifications | Unchanged: anchored to a known reading. Nothing in this step registers a claim about a source that has no checked link. |
| C7 | What a coverage record says | The record of the derived coverage names the schedule, its closer and the two schedule facts used, and states that coverage gives a witnessed label and a representing valuation, not a displayed model. |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| H1 | B8.0's messages, pinned | Required for B8.0 |
| H2 | For `qa` in the fresh client: `sound`, `covered_at`, `correct_at` at the default schedule, emitted by the command; their statements equal P11's hand declarations (`example : … := rfl` or `Iff.rfl`) | Required for B8.2 |
| H5 | That the emitted declarations don't depend on P11's hand declarations: by their dependencies (`collectAxioms`-style closure over constants, or the evidence record), not by `rfl` between proofs, which holds for any two proofs of one proposition | Required for B8.2 |
| H3 | The same at a second schedule, with the first schedule's declarations untouched | Required for B8.2 |
| H4 | Axioms of every emitted declaration: at most `propext`, `Quot.sound` | Required |

## Tests

| Id | Test |
| --- | --- |
| T1 | The fresh client imports the query and registers `qa_sourceA` only; it contains no claim declaration written by hand. |
| T2 | The command run twice; then for a second schedule (C5). |
| T3 | Leaf progress removed from the schedule's facts: coverage refuses and names the missing fact; soundness and certification still emit. |
| T4 | A joint theorem registered for another program, another context, another reading, another encoding and other instances: five refusals, each before anything is emitted (check that no declaration was added). |
| T5 | Two conflicting registrations for one query: refusal that names both. |
| T6 | P11's mutants (`P11Mutants.lean`) through the new route: each is refused by the claim that refused it before. |
| T7 | A scalar query from step B7, unchanged output (C3). |

## Acceptance criteria

1. `P11Query.lean` loses `qa_sound`, `qa_covered` and the join, or keeps them only as the reference that H2 compares against, marked so.
2. The registration fixture of step E5 covers this route: a declaration the route emits and doesn't record fails the fixture (show the failing form once, then the fix).
3. `lake exe coverage` and `lake exe inventory` pass; `AuditAll` re-pinned.

## Out of scope

Generating the joint source theorem (V11). Key consistency and legality at a `match` (P12). The display of answers. Renames.

## What to report back

`doc/reports/REPORT-B8.md`. Design findings matter most: whether C2's five checks are the right ones or one is implied by another; whether a capability registry keyed by kind is enough or the statement's shape must be recorded at registration; anything in the join that still depends on a name. `doc/TRACE.md` section 98 is reserved.
