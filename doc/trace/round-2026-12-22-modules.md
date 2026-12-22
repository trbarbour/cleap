# Design round of 22 December 2026 — module boundaries

After [#329](https://github.com/trbarbour/cleap/pull/329). The [brief](../TASK-MODULES.md) records the work to do. M1, M2, A1, A2 and G below are local headings in that brief.

| Facility | Requirement | Evidence and outstanding work |
| --- | --- | --- |
| Public laws and explicit implementation access | L13, L24, L25 | [Architecture §11](../ARCHITECTURE.md#11-information-hiding). M1 and M2 owe public-client and negative visibility tests on the pinned toolchain. |
| Controlled rebuild propagation | L26 | [I6 F2](../reports/REPORT-I6.md) and [P22 §7](../reports/REPORT-P22.md). M1 and M2 owe clean and incremental comparisons. |
| Inventory independent of generators and unrelated tests | D29, L26 | [I9](../reports/REPORT-I9.md) separated the library list. A1 and A2 owe omission, invalidation and full verdict comparisons. |
| Independent validation and generator boundaries | L15, L25, L26 | [Architecture §12](../ARCHITECTURE.md#12-stable-dependencies). G owes a measured split and unchanged required checks. |

Documentation only. No toolchain change, conversion, timing experiment or new audit result is claimed here.
