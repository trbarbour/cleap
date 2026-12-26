# Step CA20G: repair the tripled transitions (26 December)

Source: `doc/TASK-AGDA-CA20.md`, CA20G (PR 691). Starting commit `790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54`. Report `doc/reports/REPORT-CA20G.md`. Changed: `agda/clients/CA17B/Machine.agda`, `agda/clients/CA18F/Machine.agda` and `agda/ca19k/run.py`. New: `agda/clients/CA20G/`, `agda/test/refused/CA20G/`, `agda/ca20g/` and `agda/caf3/inventory/CA20G.tsv`. Shared modules, `check.sh`, CI, the pin and all other steps are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. One computation for each intended transition, in both searches | `once` in both `Machine.agda` | `ca20g/run.py`, `ca19k/run.py`: exact counts |
| R2. No import from CA19K | The helper is private in each file | The files' imports |
| R3. Both APIs kept, all downstream proofs checked | No exported name or type changed | CA17B, CA18F and CA19K pass unchanged; `Lists.ask-same`, `Tries.ask-same`, `resume-same` |
| R4. Old measurements stay | `ca19k/recorded.txt`, `raw.csv`, `memory.txt` unchanged | New text in `ca20g/recorded.txt` |
| R5. The driver requires one | The count in `ca19k/run.py` | `run.py check` |
| R6. The defect as a disposable mutation | `VERSIONS` in `ca20g/run.py`, one for each file | 3 in the generated code, 141, 693 and 2,301 in the counts |
| R7. Seen independently of the repeated request | `tick` and `advance` are counted apart | The mutants have the right number of `tick`, and `twice` hasn't |
| R8. 47 against 141, and longer sessions | `SESSIONS` | `ca20g/counts.txt` |
| R9. Labels, replies, phases, interrupted transfer | CA19K's comparison, on all three programs | 33,101 sessions each, with a pause after every microstep of the small trees |
| R10. Generated code and counters at low optimisation, then the normal build | `written`, `entered`; then `Timed` | `counts.txt`; checksums and allocation |
| R11. No change to charging | `tick`, `ask` and `resume` untouched | `tick` as before |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA20G/{Lists,Tries}`, and the two repaired modules | Verified core | None |
| `test/refused/CA20G/Opaque` | Refused | None |

## Decisions, and what was rejected

**A transparent helper, not CA19K's opaque function (R1, R3).** The brief names the opaque one. With it `CA17B.Same` fails, since its proofs compute with the transition. `CA19K.Same` rests on the same computation, and this step may not edit it. The planning thread of PR 691 proposed the helper, and I checked it again here.

**Not a match on the record.** It would need no helper. But the compiler unfolds it to the three fields, and the transition is there three times again.

**The count is a test and not a theorem (R6).** Both versions of the step are equal for Agda, so no proof can tell them apart. Only the compiled program can.

**The old transition is kept as a definition in the new modules (R3).** That the landed proofs still pass shows only that nothing they mention has changed. The equations say it for all states.
