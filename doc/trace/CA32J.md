# Step CA32J: a batch of demands in bounded pieces (28 December)

Source: `doc/TASK-AGDA-CA32.md`, CA32J (PR 1315). Report `doc/reports/REPORT-CA32J.md`. Starting commit `be9e3a710e05983cd126d2d6187236abf04083e6`. New files only, under `agda/clients/CA32J/`, `agda/test/refused/CA32J/` and `agda/ca32j/`, and `agda/caf3/inventory/CA32J.tsv`. The step imports landed modules only. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. Bounded pieces after one code check | `Pieces.in-pieces`, `serve` | `all-short`; steps over two codes in `recorded.txt` |
| R2. Every verdict and all returned credit kept | `each-piece`, `joined` | `PIECES`, `nothing-lost`; `in-threes`; engine `p` |
| R3. The final ticket kept | `all-of` | `pieces-are-batch` |
| R4. The empty batch with a wrong code | `serve` compares before the first piece | `pieces-are-batch`, `refuses`; `codes`; `CheckedByPiece` refused; engine `i` |
| R5. Split equivalence for validated input | `PIECES`, for any division and any step | Its proof, by CA31J's `two-batches` |
| R6. Zero grants | Nothing special | `in-threes`; 4,096 demands of 0 |
| R7. Decisive early results | Nothing special | `no-news`; `in-threes`; "decided on the way" |
| R8. Cancellation after a prefix | `taken`, `stopped` | `TAKEN`, `stopped-is-batch`, `goes-on-as-batch`; `after-one`; `StoppedCredit` refused; engines `s`, `g`, `w`; the `fill` column for `S` in `recorded.txt` |
| R9. Retained and streamed replies for thousands of demands | Engines `P`, `R`, `B` | `times.txt` |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA32J/{Pieces,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA32J/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings, `Agda.Builtin.Strict` |
| `ca32j/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA32J/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**A piece has n + 1 demands (R1).** A length of 0 would need a rule of its own, or a proof that it isn't 0.

**The theorem is for any division (R5).** `in-pieces` is only one of them. Another rule for the length needs `nothing-lost` for itself, and nothing else.

**The saved reply stands behind each piece (R8).** With replies alone a caller that stops would have to ask for all of it again. The type names the question, so it can't go to another ticket.

**No check of the code at each piece (R1, R4).** It lets another code through if there is no demand, and costs a walk over the code each time.

**A stopped caller compares again when it comes back (R8).** Between the two calls the ticket was out of the desk's hands.

**Strict sums in the program (R9).** Without them the sums themselves could hold on to replies, in every way alike, and nothing about pieces would show.

**The division takes a pair apart only where its parts are used (R1, R8).** Matching on the pair made the first piece wait for the whole list. The review of PR 1361 found it.
