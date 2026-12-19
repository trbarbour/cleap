# Task brief: step E6 (what the gate actually checked; generated types; the owner's capability contract)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-NEG2-S10-V9-V10-E5-P10-P11.md` (its section on E5, and step 1 of its order), `doc/reports/REPORT-E5.md` (F3, F4), and `doc/DESIGN.md` D29, D42, L13

## Goal and scope

Step E5 found that the count gate's audit doesn't cover every module (F3), that generated inductive types are recorded nowhere (F4), and that the owner scan finds a foreign instance and can't find a missing one.

Parts, in stop order:

- **E6.1** Gate coverage: expected against checked.
- **E6.2** Generated types.
- **E6.3** The owner's capability contract.

You may edit `Audit/`, `Cleap/Meta/CountGate.lean` (recording only), `Cleap/Meta/Capability.lean` (the recording table only; `doc/TASK-B8.md` edits its claims part), the CI workflow, and a contract module in `Cleap/Std/`. Don't edit a generator's output.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A change that adds generated declarations merges `main` and re-pins `Cleap/Bridge/AuditAll.lean` before review. Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| Q1 | Coverage is by pair | The unit is a pair of audit kind and declaration name. *Expected* comes from the recording extensions over the whole inventory. *Checked* is what each audit job reports having run. The gate passes when the two sets are equal; the difference is printed both ways. |
| Q2 | Importing isn't checking | A job that imports a module with a recorded gate and doesn't run the gate audit on it contributes nothing to *checked*. |
| Q3 | Types | A generator that emits an inductive type records it in `generatedTypeExt`. Its check covers the mutual group, every constructor and recursor, the auxiliaries Lean adds (by the written rule of E5), and that nothing in the group is `unsafe` or `partial`. |
| Q4 | Memo scope | Facts about a constant are cached across roots. A result relative to a scope is keyed by the inventory's hash and is not reused after the inventory changes. |
| Q5 | The contract | Per owned lift: a table of capability, the operations it supports, and the hypotheses on fields. The check reports a capability in the table with no instance, and an instance with no row. A derived lift of comparable shape is a reference test only. |
| Q6 | The product's rows | Branching, demand bound (one class after step P12), generator facts, projections, legality, joint meaning. If P12 hasn't merged, the two classes are two rows and the report says so. |
| Q7 | Both owner checks stay | The scan for foreign instances and the selected-instance check. |

## Theorems

None. This step is checks and their negative tests.

## Tests

| Id | Test |
| --- | --- |
| T1 | The gate job omitted from the workflow's matrix, in a test configuration: coverage fails and names the unchecked pairs. |
| T2 | A fixture module with a recorded gate, imported by a job that doesn't audit it: fails (Q2). |
| T3 | A fixture generator that emits an inductive type and doesn't record it; one that records it with an `unsafe` constructor: two failures. |
| T4 | The inventory changed between two runs: no scoped result reused (Q4). |
| T5 | A row removed from the product's contract; an instance removed in a fixture copy: two failures (Q5). |
| T6 | Time and memory of the whole audit, before and after, in the report. |

## Acceptance criteria

1. `lake exe coverage` reports expected and checked counts per audit kind.
2. The exception list stays empty.
3. CI runs the new checks; a docs-only change still skips CI.

## Out of scope

Renaming namespaces to match modules. The decoder: it stays versioned and by binder name, and it can't detect two interchanged arguments of one type; no check is asked for that.

## What to report back

`doc/reports/REPORT-E6.md`. Design findings matter most: whether *checked* can be produced without trusting the job that reports it; which capabilities of the product had no natural row; anything recorded that no check reads. `doc/TRACE.md` section 104 is reserved.
