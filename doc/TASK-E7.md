# Task brief: step E7 (the audit after E6: fixtures, one instance, two providers, uniform groups)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-S11-V12-G1-P12-E6.md` (its section on E6, and step 1 of its order), `doc/reports/REPORT-E6.md` (F3, F4, F6, F7, F9), and `doc/DESIGN.md` D29, D42, L13

## Goal and scope

Step E6 left six small things. None changes what the audit means; each removes a way for it to say more than it knows.

Parts, in stop order:

- **E7.1** The duplicate product instance.
- **E7.2** The bypass fixtures.
- **E7.3** Two providers of one instance.
- **E7.4** A mutual group has one classification.
- **E7.5** The record of selected instances: read, or gone.
- **E7.6** The memo's comment; the three states in the output.

You may edit `Audit/`, `Cleap/Std/ProdGen.lean` (the one instance), `Cleap/Std/Contract.lean`, `Cleap/Tests/CapsuleCount.lean`, a new fixture module, `Cleap/Bridge/AuditGates.lean`, `Cleap/Meta/Audit.lean` and the recording part of `Cleap/Meta/Capability.lean`. `doc/TASK-B8.md` edits the claims part of that file; `doc/TASK-P13.md` edits `Cleap/Std/ProdGen.lean` elsewhere.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A change that adds generated declarations merges `main` and re-pins `Cleap/Bridge/AuditAll.lean` before review. Do not edit `doc/DESIGN.md`.

## What was checked before this brief

By reading at `5b82050`: `instTypedShape : TypedShape (Prod.L α β) (α' × β')` is declared in `Cleap/Std/ProdInst.lean` and again in `Cleap/Std/ProdGen.lean`, both as `⟨.fail, .cut, .choice, .guard⟩`; `groupOf` (`Audit/Types.lean`) sets `predicate` from the type it was called on and doesn't look at the other members' sorts. The pins on `main` are 2,158 generated declarations, 7,440 proofs and 72 generated types; REPORT-E6's opening quotes older counts.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| M1 | Which instance stays | `ProdInst`'s, beside `TermTyping`. `ProdGen`'s goes. Synthesis is tested in a module that imports only `ProdInst`, one that imports only `ProdGen`, and one that imports both. |
| M2 | Bypasses | The three deliberate bypasses move to a fixture module that no production module imports. The ordinary gate job requires an empty bypass list. A negative test shows the fixture still triggers detection. |
| M3 | Two providers | A check for two instances with the same normalised head and overlapping hypotheses, within one contract row. An intentional specialisation is declared in the contract, with its reason; an undeclared one fails. |
| M4 | Groups | `groupOf` checks that every member of the mutual group has the classification of the first, and fails otherwise. If the generator guarantees it, the report says where; the check stays. |
| M5 | Predicate profile | A generated predicate family (a declaration whose applications are propositions) may have the proof profile. Types in `Type`, and computational definitions, keep the strict one. Any auxiliary that can compute data independently of an erased proof has its profile pinned. |
| M6 | `selectedInstExt` | Either a regression check reads it in a client, comparing the recorded selections with those of the combined client and reporting drift by class, or the record is removed. If kept and provenance matters, the instance arguments are recorded by role at elaboration; a flat list of constants isn't kept as if it were that. Choose, and say why. |
| M7 | Memo | Local to one environment, generated set and inventory. The comment that different scopes never share results is corrected: the hash doesn't justify it; a fresh memo per scope does. No sharing across runs is added. |
| M8 | Three states | `lake exe coverage` prints, per audit kind: expected, examined, and verdict met. For gates the third column is marked as resting on pinned output. |
| M9 | Counts | The report quotes counts with the revision and the pins they come from. |

## Theorems

None.

## Tests

| Id | Test |
| --- | --- |
| T1 | M1's three import shapes. |
| T2 | A bypass added to a production test module: the ordinary job fails. The fixture: detection fires. |
| T3 | A fixture with two providers for one head: fails. The same declared as a specialisation: passes. A class in two rows (E6's C6): still fails. |
| T4 | A fixture mutual group with one member in `Prop` and one in `Type`: fails (M4). |
| T5 | M6, whichever way it went: drift reported for a changed default, or no writer of the extension remains. |
| T6 | Time and memory of the audit, before and after. |

## Acceptance criteria

1. The exception list stays empty; the ordinary job's bypass list is empty.
2. The contract table has no row naming a removed instance.
3. A docs-only change still skips CI.

## Out of scope

A certificate language for the job's record. Running the checks inside the coverage process: proposed only if T6 shows it is cheap. Renames.

## What to report back

`doc/reports/REPORT-E7.md`: M6's choice and reason; anything M3 found; whether any auxiliary needed M5's pin. `doc/TRACE.md` section 111 is reserved.
