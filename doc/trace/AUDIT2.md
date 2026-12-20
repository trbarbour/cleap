# Audit check 2 through a shared memo (December 2026)

Found during step R4 (`doc/TASK-R4.md`): R4's PR 1 put `Cleap.Bridge.AuditAll` over its heartbeat budget (1,573,441 of 1,500,000; 1,521,914 without its new test module). The budget's comment says a PR that hits it should look for the cost. Fable's ruling 2 on R4 (no escalation): memoise check 2 in a standalone PR off `main`, queued before R4's PR 1.

| Facility | Requirement | Evidence |
| --- | --- | --- |
| `axiomsWalkBy`: check 3's memoised walk (cycle rule R8 of `doc/TASK-B1.md`) over any per-constant edge function; `axiomsWalk` is it over every used constant | budget H8 (`AuditAll.lean`); B1 R8 | `Cleap/Meta/Audit.lean`; `Cleap/Tests/AuditCycle.lean` unchanged pins |
| `check2Set`: check 2's axioms through the walk over `check2Used`, one memo per audit run (`AuditState.check2`); `check2Axioms` stays the reference and the only source of paths, computed only for a logical-use message, so messages are byte-identical | H8; A1 F4 (check 2) | `Cleap/Tests/AuditSelfTest.lean` pins unchanged |
| `#audit_check2_equal`: the shared memo equals the reference in both orders | soundness of the memo | `AuditSelfTest` (11 fixtures, `compUse`/`proofUse` with non-empty sets), `AuditCycle` (the type/constructor cycle); once over all 14,020 recorded roots of `main` (scratch run, 20 December): equal |

Measured on `main` 15a29f6 (heartbeats in `maxHeartbeats` units, both audit calls of `#audit_generated`): check 2's reference walk over all definitions costs 424,607; the whole audit with the memo costs 1,053,542 (before: about 1.45M). The next cost is check 1, `runComp` and G1 (about 890k on R4's branch before the memo); splitting the job (E5.5) is the integration thread's to schedule.
