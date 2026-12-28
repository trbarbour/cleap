# Step CA31I: an indexed reader made again from a saved place (28 December)

Source: `doc/TASK-AGDA-CA31.md`, CA31I (PR 1259). Report `doc/reports/REPORT-CA31I.md`. Starting commit `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7`. New files only, under `agda/clients/CA31I/`, `agda/test/refused/CA31I/` and `agda/ca31i/`, and `agda/caf3/inventory/CA31I.tsv`. The step imports landed modules only. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. Reconstruction from a split prefix, fuel and first decisions | `Place.back`, `down`, `way` | `comes-back`, `only-its-own` |
| R2. Rebuilding on each return against a typed index that is kept | `Exact.Held`, `index-of`; engines `k`, `r`, `s` | `return-writes`; `recorded.txt`, `times.txt` |
| R3. Identical remaining replies and status, on both branches | `back`, `still` | `on-from-place`, `same-still`; `both-sides`, `after-the-cut`; engines `r`, `s`, `t` |
| R4. No reuse after an opposite choice | `Held` and `Kept`, indexed by the choices | `KeptIndex` refused; `crossed`, `misfits` |
| R5. No reuse after a changed original decision | `Place`, indexed by the request; `Slip`, `admit` | `OtherDecisions`, `ChangedSlip` refused; `no-other`, `unseen-change`; engines `x`, `u` |
| R6. Retained history and short blocks accounted for | Engines `m`, `n`, `o` for live data; blocks of 2 and 8 names beside the landed list | `times.txt`; `one-block`, `three-returns` |
| R7. No file format change | Slips are values in one process | No file outside the step changes |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA31I/{Place,Exact,Cost,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA31I/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings |
| `ca31i/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA31I/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The choices are read off the block's own decisions (R1).** A reader that notes its way would need another state than CA30I's, and the theorems would be about that one. The newest decisions of a block, as many as were drawn, are its choices.

**The theorem is about the whole state (R1, R3).** Equal replies would follow from equal answers of the search too. Equality of states says more: nothing that happens later can tell the two apart.

**The other direction as well (R4, R5).** `only-its-own` says that an accepted place is one where the reader comes by. Without it a wrong row could start a reply that the search never gives.

**The row is tested, and not only its length (R4).** The next row is computed from the last one, so a row that isn't one of the store's would lead to others.

**Fuel and decisions are compared, the choices are not (R5).** Wrong choices lead nowhere, and `back` sees that. A changed decision can stay unseen (`unseen-change`).

**The status of the blocks passed isn't saved (R3).** The brief asks for the remaining one. The whole one needs the request only.

**The solved conditions aren't part of a place (R1).** They are larger than the choices, and need a test of their own.
