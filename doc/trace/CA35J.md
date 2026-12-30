# Step CA35J: getting a lost answer again (30 December)

Source: `doc/TASK-AGDA-CA35.md`, CA35J (PR 1507). Report `doc/reports/REPORT-CA35J.md`. Starting commit `7e6261fac493e606c37f0c6597398a549b8a5fa4`. New files only, under `agda/clients/CA35J/`, `agda/test/refused/CA35J/` and `agda/ca35j/`, and `agda/caf3/inventory/CA35J.tsv`. The step imports landed modules only. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. One-response recovery over CA34J's owner | `Keeper`, `recover`, which calls `serve` | `AGREES` |
| R2. The identical command just before gets the saved reply and the current handle, and no grant is spent | `just-before?`, `same-act`, `recalled` | `AGAIN`, `RECOVERS`, `HANDLES`, `TOTAL`; `RetryGrants` refused |
| R3. A changed payload with the old handle is refused | `same-act` | `CHANGED`, `BACK`; `changed`; `ChangedGetsAnswer` refused; 4,026 compiled cases |
| R4. An older replay is refused | `just-before?` | `OLDER`; `older`; `OlderIsKept` refused; 2,779 compiled cases |
| R5. A lost final reply, a pause and a refusal between attempts | `recover` | `every-one-lost`, `after-closing`, `pause-between`, `refusals-between`, `wrong-code-between`; `LOSSY` |
| R6. Agreement on the accepted history under single-owner sequencing | `delivered` | `ALL-AGREE`, `HISTORY`; engine `r` |
| R7. A bound on retained replies | `last : Maybe Kept` | The type |
| R8. Bytes reported separately | Engine `M` | `times.txt`; report, section 5 |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA35J/{Recovery,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA35J/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings, `Agda.Builtin.Strict` |
| `ca35j/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA35J/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The keeper calls CA34J's `serve` and looks at the kept answer only behind a refusal (R1, R6).** So the owner inside can't go another way, and CA34J's theorems carry over in one line each. An owner written anew would need them all again.

**The kept handle isn't stored (R2).** It is the one just before the current one. A stored one could disagree with the owner, and a theorem would have to say that it doesn't.

**`again` is a constructor of its own (R2).** The sender may treat it like `new`, as `heard-as` does. Without it nobody could see that nothing was granted.

**The whole act is compared, and no digest of it (R3).** A digest is shorter to keep, but two acts can have the same one, and then `BACK` would be false. The code costs no bytes, since the session holds it anyway.

**One answer, not a window of several (R4, R7).** A sender who waits for each answer is never more than one behind. A longer window needs a rule for when an answer may be forgotten.

**A changed command gets CA34J's reasons (R3).** Saying that the handle is the last one, but with another act, would tell a stranger something about the kept command.
