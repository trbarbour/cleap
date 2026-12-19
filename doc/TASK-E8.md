# Task brief: step E8 (a failed generator leaves nothing; the claims command in three phases; exceptions with evidence)

19 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-B8-V11-G2-NEG3-P13-S12-E7-V13.md` (its sections on B8 and E7), `doc/reports/REPORT-E7.md` (F2, F4), `doc/reports/REPORT-B8.md` (F7, proposals 2 and 3), and `doc/DESIGN.md` D29, D41, D42

## Goal and scope

Step E7 found that a kernel error caught by a metaprogram can leave the failed declaration's names in the environment as axioms, while the command returns normally. Only the audit's axiom rule would notice. Every generator that emits several declarations is exposed.

Parts, in stop order:

- **E8.1** The list of generators that emit more than one declaration.
- **E8.2** Rollback: environment and registrations.
- **E8.3** The claims command in three phases.
- **E8.4** Mismatch diagnostics from the theorem's own type.
- **E8.5** Exceptions to the two-provider check, with evidence.
- **E8.6** `kept` and `keptP`, if cheap.

You may edit the generators' elaborators (`Cleap/Meta/`, `Cleap/Bridge/GraphGen.lean`), `Audit/Contract.lean`, `Cleap/Std/Contract.lean` and test modules. Other briefs edit generators' *output rules* in the same files (`doc/TASK-G3.md`: `GraphGen`; `doc/TASK-P14.md`: `Keys`, `Connect`; `doc/TASK-V14.md`: the pair-source emitter). Keep this step's changes to the command wrappers, and merge `main` before review.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.** A change that adds generated declarations merges `main` and re-pins `Cleap/Bridge/AuditAll.lean` before review. Do not edit `doc/DESIGN.md`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| H1 | Atomic by default | A command that emits several declarations either commits all of them and their registrations, or none. On any failure it restores the environment and every extension it wrote. One shared wrapper; no generator rolls back by hand. |
| H2 | What "none" means | After an injected failure: no declaration, no recovery axiom, no claim slot, no origin record, no audit record. A retry under the same names succeeds. |
| H3 | Partial on purpose | A command that deliberately emits partial evidence (the claims command, when a schedule fact is missing) validates each claim before committing it, and commits claim by claim. A claim that fails after validation rolls back that claim only, and is reported. |
| H4 | Three phases | `#logic_derive_claims` is split into resolution, validation and emission, per claim. A conflict found in any phase rolls back the request. A missing schedule fact removes the claims that need it and no others. The elaborator's raised heartbeat limit goes if the split allows. |
| H5 | The second check | The audit's axiom scan stays, unchanged. |
| H6 | Diagnostics | On an instance or statement mismatch, the argument expressions in the registered theorem's type are shown beside the freshly elaborated ones. No snapshot of instance names is recorded. If one role can't be recovered from the type, that role alone is stored with its origin, for the message only; the reconstructed statement stays the authority. |
| H7 | Transport | Two encodings that agree extensionally still mismatch. The message says that a transport theorem is the way across. No automatic transport. |
| H8 | Exceptions | Each declared specialisation in the contract carries: two distinct providers, a reason, a minimal client module in which the intended provider is selected (checked by elaboration), and a test under the combined imports. Where the providers' executable operations differ: an explicit choice at the use, or a preservation theorem, named in the row. An exception without these fails. |
| H9 | `kept` | `kept` becomes `keptP` at the slice policy if the common definition can live in `KicsLean/BranchDelivery.lean` without a cycle; otherwise an equality lemma in `KicsLean/DeliveryPolicy.lean`. No statement changes. Skip if it costs more than an hour. |

## Theorems

None, apart from H9's equality.

## Tests

| Id | Test |
| --- | --- |
| T1 | For each generator of E8.1: an error injected after one successful declaration. H2's five absences, then a retry. |
| T2 | The claims command: a conflict at the start, and a failure after the first emission (H3, H4). |
| T3 | Leaf progress missing: certification and soundness are committed, coverage isn't, nothing else is disturbed. |
| T4 | B8's diamond: the message shows both encodings' expressions and mentions transport (H6, H7). |
| T5 | A fixture exception lacking a minimal client; one whose minimal client selects the other provider: two failures (H8). |
| T6 | A fixture that leaves a recovery axiom on purpose: the axiom scan still finds it (H5). |

## Acceptance criteria

1. No generator outside the shared wrapper catches a kernel error and continues.
2. The exception list stays empty; pins move only by counts.
3. A docs-only change still skips CI.

## Out of scope

A certificate language for the audit's record. Renames. Any change to what a generator emits on success.

## What to report back

`doc/reports/REPORT-E8.md`: E8.1's list; any generator that had left something behind before the change; what H6 could and couldn't recover from a type. `doc/TRACE.md` section 119 is reserved.
