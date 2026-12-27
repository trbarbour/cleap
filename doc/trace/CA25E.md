# Step CA25E: feasible paid prefixes as a lower number (26 December)

Source: `doc/TASK-AGDA-CA25.md`, CA25E (PR 927). Report `doc/reports/REPORT-CA25E.md`. Starting commit `a5558f9c4fc1f028983c2952829f9404ea8a0f84`. New files only, under `agda/clients/CA25E/`, `agda/test/refused/CA25E/` and `agda/ca25e/`, and `agda/caf3/inventory/CA25E.tsv`. It imports landed modules only: CA12D, CA14C, CA18D, CA19B, CA20C, CA20D, CA21E, CA22I, CA23F and the shared core, and `run.py` uses `agda/ca23f/run.py`. Those, `check.sh`, CI and the pin are unchanged. Nothing comes from CA25D or CA24R.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. CA22I's actual traversal returns h as well as the upper number | `Prefixes.walk`, `feasible-prefixes`, `estimated` | `same-walk`, `same-upper`, `same-state` |
| R2. The weighted lower bound under coverage | `Prefixes.lower` | `block-lower`, `stopped-lower`, `sound`; `PrefixesUntested`, `OutsideForgotten` refused |
| R3. Comparison with CA23F | `Against` | `sharper`; `equal`, `up-to-the-end` |
| R4. Refinement as fuel grows, up to and through completion | `Trees.grows` | `rises`, `refines`, `refines-by`, `settles` |
| R5. x = y, x required, an impossible prefix, an unrequested split, presets | The controls | `equal`, `required`, `free-or-none`, `unrequested`, `as-requested`, `preset`, `repeated`; `SplitUnrequested`, `StoppedSplitCounted` refused |
| R6. No additional solver starts | One walk for both numbers | `same-walk`; `ca25e/run.py`, `recorded.txt`, `times.txt` |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA25E/{Prefixes,Trees,Exact,Against,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA25E/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings |
| `ca25e/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA25E/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The walk keeps CA22I's marked ends, and doesn't ask again (R1, R6).** A second traversal for h would need a proof that it asks the same questions, and compiled code would start the solver twice.

**The weight is at the end, as "none" for a stopped split (R2).** CA22I marks a stopped split "yes" without a question. A count of all "yes" marks would be wrong there.

**The weight is per block, and not per prefix (R2).** All prefixes of a block leave the same requested keys to nobody. A prefix's own count of open keys includes those that the block still draws.

**Soundness goes through refinement (R4).** The lower number only rises, and at the plan's height it is the final number. A direct proof would count assignments below each prefix a second time.

**The comparison is with CA23F's interval itself, and doesn't use CA24R (R3).** CA24R compares CA22I's own two numbers with CA23F's, and isn't in the starting commit.
