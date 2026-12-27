# Step CA26E: avoid pairwise repetition constraints (26 December)

Source: `doc/TASK-AGDA-CA26.md`, CA26E (PR 975). Report `doc/reports/REPORT-CA26E.md`. Starting commit `aa683e364f5bcb4fb99c9f21cb377e7c0590e88b`. New files only, under `agda/clients/CA26E/`, `agda/test/refused/CA26E/` and `agda/ca26e/`, and `agda/caf3/inventory/CA26E.tsv`. It imports landed modules only: CA12D (support), CA14C, CA15A, CA15C, CA18D, CA19B, CA20C, CA23F (support) and the shared core. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. One link to a representative for each later occurrence, in a private solver input | `Linked.representative`, `links`, `linked`, `solved-by-links` | `star`; `SameConditions` refused |
| R2. Equivalent models | `Linked.linked` | `linked-right`, `same-models` |
| R3. The actual ordered rows | `Linked.solved-by-links` | `same-rows`; `rows-by-hand`, `as-before`; `ca26e/run.py`, `recorded.txt` |
| R4. Presets preserved | `Linked.lesson` | `linked-right`; `preset`, `latest`, `presets-needed`; `PresetsDropped` refused |
| R5. Why dropping all repeated-key constraints fails | `Controls.without-links` | `links-needed`, `decided-anyway`; `LinksDropped` refused |
| R6. Comparisons and constraints apart, for one key, all different and groups in turns | `Linked.compared`, `Controls.numbers` | `conditions`, `compared-≤`; `six`, `threes`; `ComparisonsSaved` refused; `recorded.txt` |
| R7. The cost of finding representatives included | `Linked.steps` | `compared-≤`; engine `s` in `recorded.txt`, `times.txt` |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA26E/{Linked,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA26E/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings |
| `ca26e/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA26E/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**A decided key gets its bit at each place, and no link (R1, R4).** The bit already says that the places are equal. A link beside it would be a second condition for the same fact. So each position has at most one condition, and `conditions` counts them exactly.

**The link goes to the first place, and not to the place before (R1).** Both make a tree. With the first place the list of seen keys holds each open key once, and never changes an entry.

**A list of seen keys, searched one after another (R6).** The keys have an equality test and no order in the shared code. A tree over the bits of a key would need fewer comparisons where many keys differ, and a new data structure.

**The proof reads an earlier place as a decision (R2).** CA18D's test adds the bits of a row to the decisions on its way. The scan does the same with positions in place of bits, so one induction is enough and no pair of positions is mentioned.

**CA19B's `told` is left as it is (R1).** Its users don't change. Whether to replace it is Tim's decision.
