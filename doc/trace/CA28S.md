# Step CA28S: the probe for one more answer is needed (27 December)

Source: the brief CA28S in `doc/TASK-AGDA-CA28.md` and "Closing the counted-probe gap" in `doc/REVIEW-AGDA-CA27.md` (PR 1037). Base `7d2ed620e4f2d8f172b2ced959d7d703ca1903de`, which has CA27J. Report `doc/reports/REPORT-CA28S.md`. New files only: `agda/clients/CA28S/`, `agda/test/refused/CA28S/`, `agda/ca28s/`, `agda/caf3/inventory/CA28S.tsv`, the report and this page. It imports landed modules only.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. The actual counted caller | CA25K's `Caller (Reply A)` and `views-counted` in all statements | The types |
| R2. Realisable on both stores | `Pairs.steady-fine`, `changed-fine`, `Needed.start`, `start-changed` | CA27J's `fresh-shows`; `Controls.words`; `ThreeAnswers` refused |
| R3. One affected change for each probe | `Pairs.shows-change`, `replies-alike` | `Needed.same-reply`; `check.py` |
| R4. The same along an adaptive run | `Unseen.unnoticed`, `misses-here` | `Needed.missed`: requests and result |
| R5. CA25K's upper bound met | `Needed.needed`, `no-more` | Their proofs; `Controls` |
| R6. n = 1 | `Controls.one-answer` | By computing, all four pairs of stores |
| R7. The last answer exchanged | `Controls.two-answers` | The same |
| R8. A quota beyond the word | `Controls.beyond`, `last-one` | The same |
| R9. A promise of the number of answers | `End.goes-on`, `Pairs.as-many-answers`; `Promised.promised-find` | `Controls.too-few`; `OneProbe` refused; `check.py` |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA28S/*` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA28S/*` | Refused, outside both | The core's | None |
| `ca28s/check.py` | A test, run by hand | | |

## Decisions, and what was rejected

**A bound for each side, and not for the sum (R4).** CA25K.Blind has it for the sum of both sides. With that a caller could still save on one side. `Unseen` counts one side's probes, and the sum follows.

**The searches from their beginning directly (R2).** CA27J goes by snapshots and a caller that asks for one transition less. Here the words of the searches are used as they are, and no caller is changed.

**Two forms of the last change (R9).** One more answer is the review's. It breaks a promise of n answers, and so says nothing about callers with that promise. `goes-on` keeps the promise, and is as hard to see. Both are one proof with a parameter.

**Correct on these pairs only (R5).** `Right-near` asks for less than a caller that is right for all searches. So the bound is stronger, and the upper bound is for all.

## Left open

See the report, section 6.
