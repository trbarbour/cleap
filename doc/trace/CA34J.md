# Step CA34J: an owner of one current session (29 December)

Source: `doc/TASK-AGDA-CA34.md`, CA34J (PR 1439). Report `doc/reports/REPORT-CA34J.md`. Starting commit `792233c37b65f754441c27bf58c994f6867b4e09`. New files only, under `agda/clients/CA34J/`, `agda/test/refused/CA34J/` and `agda/ca34j/`, and `agda/caf3/inventory/CA34J.tsv`. The step imports landed modules only. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. An owner that threads one current session through finite commands | `Owner`, `serve`, `threaded` | `ONE-HISTORY`; engine `r` |
| R2. Stale and closed handles are refused | `current?`, `why-not` | `FATE`, `ONLY-ONCE`, `nothing-more`; `late`, `others` |
| R3. A failed opening consumes no grant | `met-by`, `settled` | `failed-opening`, `refused-keeps`; `wrong-code`; `RefusalUsesHandle` refused |
| R4. A demand advances exactly once in the owner's history | The turn | `ONLY-ONCE`, `TOTAL`; `each-twice`; engine `D` |
| R5. An earlier owner can still be forked | Owners are values | `FORK`, `handles-cross`; `forked`; `ForkIsNoFault` refused; engine `f` |
| R6. Duplicates, and a wrong code after a pause | `serve` | `each-twice`, `wrong-code`; 8,729 and 2,551 compiled cases |
| R7. The premise of sequencing, stated | `threaded` | `ONE-HISTORY` is about `threaded` only; report, section 3 |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA34J/{Owner,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA34J/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings, `Agda.Builtin.Strict` |
| `ca34j/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA34J/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**A handle is the count of accepted commands (R2, R4).** So the current one is never equal to an earlier one, and the proof is one line about numbers. Random names would need a source of them, and a proof that they differ.

**Only accepted commands use the handle up (R3).** If a refusal did too, a wrong code would lock the ticket, and a stray command could stop somebody else.

**A new owner waits, and isn't open (R1).** Then the first opening is a command like the one behind a pause, with the same check, and there is one theorem for both.

**The reason for a refusal looks at the handle first (R2).** Whoever has no current handle doesn't learn whether the session is open. After closing there is no current handle, and `over` says so.

**No defence against forking inside the owner (R5).** `FORK` shows that there can't be one for values. A linear type would do it, and Agda has none.

**The last answer is not kept (R6).** A repeated command could get it again. It is a different interface, with a choice about how long to keep it.
