# CA39A. Minimum guards over the observed triangle

[Report and commands](../reports/REPORT-CA39A.md) · [Brief](../TASK-AGDA-CA39.md#ca39a) · [Core roots](../../agda/ca39a/roots.txt)

| Requirement | Evidence in agda/clients/CA39A |
| --- | --- |
| All finite restrictions of Boolean conditions | Depth.covers, Depth.minimum-row, Minimum.lower |
| Actual names and deletion list | Minimum.minimum, Minimum.correct, Count.exactly |
| Arbitrary competing lists including duplicates | Count.one-cut, Count.many, Count.partition, Minimum.least |
| Empty and bound zero | Minimum.empty, Controls.nothing-wanted, Controls.everything, test/refused/CA39A/NoGuard.agda |
| Short zero, optional last stop, larger costs | Controls.zero-ended, Controls.last-stop, Controls.five, Thirty.at-thirty |
| Existing two-guard class | Two.necessary and Two.sufficient |

The shift keeps y absolute. This avoids treating a terminal zero as a shared stop. The proof compares cardinalities and leaves route selection and finite-fuel replies open. No shared definitions, runtime behaviour or audit rules change.
