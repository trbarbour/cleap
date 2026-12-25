# Step CA18G: thresholds on trees that stay wide (25 December)

Source: `doc/TASK-AGDA-CA18.md`, CA18G (PR 626). Starting commit `e246aad5c507151036597e348246ab60e8d795b5`. Report `doc/reports/REPORT-CA18G.md`. New files only, under `agda/clients/CA18G/`, `agda/test/refused/CA18G/` and `agda/ca18g/`, with their lines in `agda/caf3/inventory/CA18G.tsv`. CA14G, CA17C, CA17D, the runtime, shared modules, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA17C's four chains, 217 and 55 visits, before scaling | `Controls.landed-kept`, `landed-again`, `four-chains` | By `refl`; `BY_HAND` in `run.py` |
| A stem, branching, and long parallel tails | `Workloads.sustained` | `run.py check` |
| Width and tail length varied independently | `SHAPES` in `run.py` | `recorded/measured.txt` |
| Keep, restart, thresholds just below, at and above the width | `policies` | `recorded/measured.txt`; refused `BelowTheWidth` |
| Labelled outputs and status, success on the last tail | Member `l`; `on-every`, `on-last` | `run.py check`; refused `FirstTailOnly` |
| A seed that retains the root, with a deliberate control | Engines `s` and `x`; `memory` | Told apart in all shapes, or `memory` fails |
| First reply, full run, regenerated visits, waiting, live bytes, allocation, apart | `measure`; `Request.again`; `memory` | `recorded/` |
| A narrow chain | Shape 4, 0, 32; `one-waits` | By `refl`; `recorded/` |
| CA17D's stores as a separate comparison | Engines `l` and `c` | `recorded/` |
| No inference about a combination | Report, section 6 | |
| A workload where the policy loses | Five of the six shapes | `recorded/measured.txt` |
| Seven interleaved rounds, a warm-up, fresh processes, raw samples | `run.py measure` | `recorded/samples.csv` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA18G/{Workloads,Controls}` | Verified core | None |
| `clients/CA18G/Program` | Executable support | `Agda.Builtin.Strict` through CA14G, CA17C and CA17D; `Char`, `String` for requests |
| `ca18g/{Main,Marked}` | Drivers, outside both | `Agda.Builtin.IO`; postulates `interact`, and `mark` in the second |
| `test/refused/CA18G/*` | Refused | None |

## Decisions, and what was rejected

**The landed engines are used as they are.** Only the trees and the reading of requests are new, so a difference in time belongs to the policy.

**The account is a formula, and not a second walk.** The shape is regular, so the number of nodes at each depth is known. CA17C has the walk already.

**The test for a held root looks at growth, and not at size.** A limit on bytes missed the control at the width 8, where a held root is only 14 KB larger. A held root must grow by an object for each tail and round.

**The second control hides the root in the builder.** A seed that is the root is easy to see in the interface. A builder that has it isn't.

**An odd time was traced with instruction counts.** The same work took a third longer with another layout in memory. Without this, it would have looked like a cost of the policy.

## Left open

Tails of different lengths. Larger widths. A threshold together with compressed stores. Generated programs that stay wide.
