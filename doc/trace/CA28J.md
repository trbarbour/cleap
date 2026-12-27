# Step CA28J: fresh searches with a first limit of zero (27 December)

Source: the brief CA28J in `doc/TASK-AGDA-CA28.md` (PR 1037). Base `6e98e1c3dd945540de99df884d82dddcf21c889b`. Report `doc/reports/REPORT-CA28J.md`. New files only: `agda/clients/CA28J/`, `agda/test/refused/CA28J/`, `agda/ca28j/`, `agda/caf3/inventory/CA28J.tsv`, the report and this page. It imports landed modules only. CA27J, which has the number 3 from a model and one example, isn't landed, and nothing of it is used.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. CA11J's searches with first limit 0 | `Roots.start` | The types |
| R2. The first two transitions for every root | `leaf-notes`, `notes-1`, `notes-2` | Their proofs; `check.py` |
| R3. Quota three | `notes-3`, `Earliest.at-three` | The same; `Controls.same-left` |
| R4. The earliest isolated difference | `Earliest.Alone` | `not-before-3` |
| R5. A sharp example | `Controls.on-left`, `on-right` | `sharp`, `its-notes`; `AtTwo` refused |
| R6. Both stores | `h` and `h′` in all statements | `All-pairs` in the examples |
| R7. A leaf against a choice that waits | `leaf-apart` | `leaf-or-choice`; `ChoiceOver` refused |
| R8. Cost apart from completion | `only-completion`, `cost-apart` | `only-answers`, `cost-and-status`, `only-cost` |
| R9. No premise about snapshots | All statements are about `start` | The types |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA28J/*` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA28J/*` | Refused, outside both | The core's | None |
| `ca28j/check.py` | A test, run by hand | | |

## Decisions, and what was rejected

**The notes first, and the pages from them (R2, R4).** CA24C and CA25K say that the notes answer each request. So the few first transitions are computed once, and hold for pages, counted replies and all callers.

**`one-later` as a statement of its own.** The proof of 3 doesn't need it. It says why the number is 3 and not only that it is.

**The leaf case not left out (R7).** A leaf and a choice differ before 3. They don't contradict the result, because they differ for two budgets. The word "isolated" carries that, so `Alone` asks for equal pages at all other budgets.

## Left open

See the report, section 6.
