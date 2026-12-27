# Step CA24R: one question per block against one per prefix (26 December)

Source: `doc/TASK-AGDA-CA24.md`, CA24R (PR 866). Report `doc/reports/REPORT-CA24R.md`. Starting commit `2a9d15560edbf60bb5c49e509014c502e6a09657`, a main that contains CA23F (PR 880). New files only, under `agda/clients/CA24R/`, `agda/test/refused/CA24R/` and `agda/ca24r/`, and `agda/caf3/inventory/CA24R.tsv`. It imports landed modules only: CA12D, CA14C, CA15C, CA18D, CA19B, CA20C, CA20D, CA21E, CA22D, CA22I, CA23F and the shared core, and `run.py` uses `agda/ca23f/run.py`. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. CA23F's interval against CA22I's on a common covered fragment | `Both.by-block`, `by-prefix`, for all plans that the request covers | `same-final`; the compiled comparison |
| R2. Containment where valid | `block-inside`, `prefix-inside`, `inside-unpaid`, `one-open-key` | `census`, `nothing-paid` |
| R3. Smallest incomparable cases | `Controls.wants-x` | `crossed`, `block-not-inside`, `prefix-not-inside`; `CrossedInside` refused |
| R4. Both end points | `lower-end`, `upper-end`, `between` | `BlockUpperTaken`, `PrefixLowerTaken` refused |
| R5. A feasible block with only two winners | `two-winners`, `crossed` | The recorded entries |
| R6. Starts and rows forced under the same demand | `Both.Work` | `prefix-starts`, `block-starts`, `fewer-starts`; `OneStartForPrefixes` refused; `run.py` |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA24R/{Both,Compare,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA24R/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings |
| `ca24r/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA24R/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The better ends are taken from both, and neither program is changed (R4).** Asking the prefixes only after the block said "yes" would save the starts where it says "no". It is a change of CA22I's program, and the comparison is about the two as they are.

**The upper end is proved through fuel 0 (R4).** Without a unit both upper numbers are the same, and CA22I's never rises with fuel.

**Starts are counted by an account in Agda and by GHC (R6).** The account has the theorem, and GHC's counting shows that the compiled programs do the same.
