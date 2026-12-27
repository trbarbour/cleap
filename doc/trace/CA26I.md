# Step CA26I: a checkpoint found by counting answers (26 December)

Source: the brief CA26I in `doc/TASK-AGDA-CA26.md` (PR 975). Base `aa683e364f5bcb4fb99c9f21cb377e7c0590e88b`. Report `doc/reports/REPORT-CA26I.md`. New files only: `agda/clients/CA26I/`, `agda/test/refused/CA26I/`, `agda/ca26i/`, `agda/caf3/inventory/CA26I.tsv`, the report and this page. It imports landed modules only, and nothing of CA25K.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. The number of answers grows with the quota, for a fixed reachable session | `Reading.grows` | The proof, for any session of either store |
| R2. The earliest transition that gives answer k, by bounded halving | `Probing.locate`; `Halving.locate-right`, `Right.found` | The proofs; `ca26i/run.py check`, part 1; `OneEarlier` refused |
| R3. Without observing costs | The type `Probing.Caller` | `ReadsTheCost` refused |
| R4. Minimality, and absence within the limit | `Halving.Least`, `one-result`, `one-probe` | The proofs; `Controls.first-one`, `no-third` |
| R5. A probe bound | `Right.few-probes` | The proof; the model's counts |
| R6. k = 0, duplicates, a long gap, the last answer before the end | | `Controls.nothing-wanted`, `equal-answers`, `long-gap`, `last-one` |
| R7. Replay work against a retained session | `Right.probe-cost`, `work-found`, `work-absent`, `tallied`, `reopened`, `going-on` | The proofs; `run.py check`, part 3, and `measure` |
| R8. A checkpoint | `Right.checkpoint`, `as-costs` | The proofs; `Controls.stored` |
| R9. Equal pages are no monotone test | `Wrong.by-pages` | `Controls.comes-back`, `misses`; `PagesAgree` refused |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA26I/*` but `Program` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA26I/Program.agda` | Support | The core's | Characters and strings |
| `ca26i/Main.agda` | Driver, outside both | `--cubical-compatible` | Input and output |
| `test/refused/CA26I/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**A caller is a tree of quotas, and is told a number (R3).** A caller that gets the reply and promises not to look at its cost would need a proof for each caller. Here the type says it.

**Halving is proved for any growing function (R2).** Then the wrong use has a clear place: the premise `Grows` fails for equal pages, and the code is the same.

**Ask for k answers, not for as many as transitions (R2, R7).** A request for k stops at the k-th answer. So a quota beyond the place costs no more than the place, and that is the bound on the work.

**Real halves, and not powers of two (R2).** With powers the arithmetic is shorter, but probes go beyond the limit. The machine divides by `div-helper`, and `halves` is its meaning for the proofs.

**The first probe is the limit (R4).** Halving first would need as many probes to find that the answer is absent as to find it.

**The place after the k-th answer is said by notes (R8).** The compressed store can hold the same decisions in different ways, so equality of sessions would say too much across stores.

## Left open

See the report, section 7.
