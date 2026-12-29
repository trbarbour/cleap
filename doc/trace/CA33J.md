# Step CA33J: demands one at a time (29 December)

Source: `doc/TASK-AGDA-CA33.md`, CA33J (PR 1378). Report `doc/reports/REPORT-CA33J.md`. Starting commit `5a3df3da925f27308e7ec899c02aec2e32423e3e`. New files only, under `agda/clients/CA33J/`, `agda/test/refused/CA33J/` and `agda/ca33j/`, and `agda/caf3/inventory/CA33J.tsv`. The step imports landed modules only. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. CA32J demand by demand, with a checked opening | `Session.opened`, `grant` | `whose`; `plain`; engine `h` |
| R2. Finite histories with pause and close | `History`, `Caller`, `End` | Their types; `paused`; `BehindClose`, `PauseIsNoClose` refused |
| R3. The list batch at each prefix | `follow`, `upto` | `HISTORY`, `never-revised`; all prefixes in `recorded.txt` |
| R4. A wrong code without a demand | `history` | `refuses`; `codes`; 1,612 compiled cases |
| R5. Cancelled before the first grant | `close` | `cancelled`; `codes` |
| R6. A new question needs a new check | The code in the type of `Session`; `pause-for` | `asks-again`; `other-behind`; `OtherQuestion` refused |
| R7. Peak memory with grants made one by one | `drive` with a caller that makes its demands, engine `G` against `L`, `P`, `B`, `R` | `times.txt` |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA33J/{Session,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA33J/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings, `Agda.Builtin.Strict` |
| `ca33j/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA33J/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The code is in the session's type (R6).** A session without it could be used for a question that nobody compared, and a comparison at each demand would cost what CA32J saved.

**A pause gives the ticket back (R2, R6).** The caller may do anything with it meanwhile, so going on is an opening like the first. A pause that keeps the session open would be the same as waiting, and needs no move.

**A refused opening is not an error of the whole history (R6).** The replies before it stand, and so does the ticket. So the end has a case for it.

**Histories as data, and callers as functions (R2, R7).** Data can be written down, cut at any move and compared with a list. A caller can look at a reply, and needs no list. `CALLER` joins the two.

**The core hands each reply to a function that goes on itself (R7).** In that way the compiled program can work out its sums before the next demand, and the core needs no strictness of its own.

**No ticket after a closing (R2).** A rest of units could be reported there too. The last reply already has it.
