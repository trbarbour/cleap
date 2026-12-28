# Step CA30J: a stopped question goes on only as itself (27 December)

Source: `doc/TASK-AGDA-CA30.md`, CA30J (PR 1202). Report `doc/reports/REPORT-CA30J.md`. Starting commit `087b1f369ed54d39dcb70968ec6951830119a4de`. New files only, under `agda/clients/CA30J/`, `agda/test/refused/CA30J/` and `agda/ca30j/`, and `agda/caf3/inventory/CA30J.tsv`. It imports landed modules only. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. The continuation tied to plan, decisions, fuel, threshold and order | `Tied.Question`, `Saved`, indexed by the question | `OtherPlan`, `OtherDecisions`, `OtherFuel`, `OtherTarget`, `OtherOrder` refused |
| R2. Split credit agrees with one demand | `Tied.more`, `parts` | `split-credit`, `one-reply`, `at-the-desk`; `in-parts`; engines `p`, `e`, `o` |
| R3. Decisive replies survive resumption | `Tied.more` | `survives`, `survives-all`; `handed-back` |
| R4. No reuse across requests, even with identical intervals | `Tied.Desk` | `refuses`, `no-crossing`, `granted-right`; `other-plan` to `other-order`, `at-desk`; `EqualBounds` refused; engines `p`, `v` |
| R5. Early and late targets against exact counting | Engine `b` beside `o` | `recorded.txt`, `times.txt` |
| R6. Field counts of the CSV output, with a quoted comma | `ca30j/run.py`, `saved` | It reads `raw.csv` again and stops at a difference |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA30J/{Tied,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA30J/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings |
| `ca30j/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA30J/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The question is an index of the type, and the evidence is an equation (R1).** An index alone would let a caller put any reply under any question. With the equation, `split-credit` holds for whatever saved reply a caller has, and not only for those made by `begin` and `more`.

**A code beside the type, for questions that arrive as data (R4).** Plans and orders have functions in them, so equality can't be decided. A hash would need a claim about collisions. The whole code is compared, once for each demand.

**The bounds aren't used as a check (R4).** `other-plan` and three more cases refute it.

**The target is tied although its harm is small (R1).** The brief asks for it, and `split-credit` would be false otherwise (`other-target`).

**No stored format.** Saving tickets outside the process is another question.
