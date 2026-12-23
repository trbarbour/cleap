# Production decision on constructive recursion

23 December 2026 · [Assignment and retry conditions](../TASK-CONSTRUCTIVE-RECURSION.md)

| Decision | Requirement | Evidence and next check |
| --- | --- | --- |
| Remain on 4.36.0 and keep L13 and D29 unchanged | L13, D29, integration rule 8 | [Accepted port](../reports/REPORT-I17.md). An arithmetic proof gaining Choice under 4.37.1 is the blocking control. No new exception is authorised. |
| Test a constructive natural-number implementation first | L13, L24 | [I17C](../TASK-I17C.md) and [candidate report](https://github.com/trbarbour/cleap/pull/373). Section A of the assignment requires a checked closure and a residual inventory. |
| Keep stock dependencies, checked reconstruction and computation distinct | L9, L13, D29 | [I17B review](../REVIEW-I17B.md). Sections B and C require an explicit target theory and independent negative controls. |

The pin, proof budgets, CI and production audit are unchanged. No new experiment or upstream communication is claimed.

**Result of the assignment (23 December):** [REPORT-I17D](../reports/REPORT-I17D.md) and [its trace](I17D.md). The decision above stands until Tim changes it.
