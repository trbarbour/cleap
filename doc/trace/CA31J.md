# Step CA31J: many small demands for one ticket (28 December)

Source: `doc/TASK-AGDA-CA31.md`, CA31J (PR 1259). Report `doc/reports/REPORT-CA31J.md`. Starting commit `c0e7d49f9158c8249a417565d5e62a1fa2ca18a7`. New files only, under `agda/clients/CA31J/`, `agda/test/refused/CA31J/` and `agda/ca31j/`, and `agda/caf3/inventory/CA31J.tsv`. The step imports landed modules only. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. A batch of credit demands for CA30J's tickets | `Batch.each-of`, `batch` | `EACH-REPLY`, `last-reply` |
| R2. One comparison of a supplied code, under a fixed interpretation | `batchC`, behind one `same-code`; `Batches means` | `own-code`; the counts of `same-code` in `recorded.txt` |
| R3. Agreement with checking every demand: intervals on the way, units returned, final ticket | `one-by-one`, from CA30J's `resume` | `once-is-enough`, `as-one-by-one`, `same-replies`, `same-last` |
| R4. Refuse mismatched codes before work | `batch` | `batch-refuses`; `refused-codes`; the last case of `times.txt` |
| R5. Zero parts, repeated zero grants, early end | `short` | `empty-batch`, `no-demand`, `zeros`, `after-the-end`, `own-batch` |
| R6. 255 small grants and two large ones | `ca31j/run.py` | `recorded.txt`, `times.txt` |
| R7. No equality test on functions | Codes are lists of numbers | `Batch` compares codes only |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA31J/{Batch,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA31J/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings |
| `ca31j/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA31J/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The replies on the way are kept (R3).** Adding the units and demanding once is faster, and CA30J proved it right for the last reply. It loses the bounds that a client asked small grants for.

**The code is compared first, also without a demand (R4, R5).** Otherwise an empty batch would hand a ticket on for a question that wasn't checked. It makes the one difference from checking one by one, which `no-demand` states.

**The step is a parameter (R3, R5).** Theorems hold for every step that counts its units. The type of a saved reply has the rest.

**`short` is no recommendation (R6).** It saves up to all sums of bounds after the end, and no time that shows.

**Codes aren't replaced by a mark or a hash (R2).** A mark would need a proof that it is unique, or a test that can be wrong.
