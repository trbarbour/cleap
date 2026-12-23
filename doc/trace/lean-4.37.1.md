# Lean 4.37.1 upgrade decision — 22 December 2026

[Port brief](../TASK-LEAN-4.37.1.md) · [Maintenance convention](../CHECKS.md#integration-rules)

| Decision | Requirement | Evidence and remaining work |
| --- | --- | --- |
| Track stable releases in isolated compatibility PRs | L23, L26 | Record the candidate and baseline commits. The implementation PR owes the comparison in §5. |
| Preserve constructivity and executable witnesses | L13, D29 | The change to WellFounded.fix requires the dependency comparison and negative controls in §2. |
| Preserve sharing and the declaration boundary | D27, L15 | [Q16](Q16.md) and [V24](../reports/REPORT-V24.md) supply the controls in §3. |
| Check implementation hiding and invalidation on each side of a boundary | L25, L26 | Repeat [I15](../reports/REPORT-I15.md) and [I14](../reports/REPORT-I14.md) under §§4–5. |

**23 December:** the stages, the preparation on 4.25.0 and the results of a trial on 4.36.0 are in [the brief of step I17](../TASK-I17.md) and in [the round's trace](round-2026-12-23.md).

This is a documentation decision. The compiler upgrade, build measurements and semantic comparisons remain open.
