# Step CA28A: CA19A's conditions behind CA19B (27 December)

Source: `doc/TASK-AGDA-CA28.md`, CA28A (PR 1037), and Tim's adoption of CA26E's proposal on 27 December. Report `doc/reports/REPORT-CA28A.md`. The brief asks for a private adapter. Since the adoption was already approved, the change is made in CA19B itself, and this step has the proof and the measurements for its readers.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. CA19A's `added`, unchanged, behind CA19B | `CA19B.Told.told` | `told-right` is `added-test`; its type is the same as before |
| R2. The ordered block reader gives the same: earlier decisions, route, price, status | None | `same-solutions`, `same-outcome`, `same-reading`, `same-status`; `all-four`; engines `r`, `e`, `p` in `recorded.txt` |
| R3. A repeated decided key, an opposite guard, a request with different keys | None | `decided-key`, `opposite`, `fewer`; `KeysNotTold`, `RefutedIsFree` refused |
| R4. Clients that look at stores or unfold definitions | `CA22I.Exact`, `CA20B.Controls`, their recorded texts | All modules that reach `Told`; report, section 4 |
| R5. Conditions, allocations and time against CA19B before | None | `ca28a/run.py`; report, section 5 |
| R6. The earlier conditions stay for comparison | `CA26E.Pairs` | `Pairs.told-right`; `CA26E.Exact.same-models` |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA28A/{Exact,Controls}`, `clients/CA26E/Pairs` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA28A/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings |
| `ca28a/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA28A/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**CA19A's conditions, and not CA26E's links (R1).** Both have one condition for each position that costs nothing. CA19A's were there already, with their proof. A second version in shared code would need its own.

**The theorem is about any conditions with the right meaning (R2).** `same-solutions` asks only that they hold of the consistent rows. So a later index, such as CA27D's, needs no new proof for the readers.

**The comparison replaces one import on a copy (R5).** The program with the conditions before is the same program, apart from that line in `CA23G.Reader` and in the program that counts conditions. So no second reader is kept.
