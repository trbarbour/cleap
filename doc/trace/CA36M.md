# Step CA36M: the credit from the beginning of a trace (30 December)

Source: the brief CA36M in `doc/TASK-AGDA-CA36.md` (#1571), over CA35M (#1528). Base `001d878051e87f7514eb0b44309bd2989dde4260`. Report `doc/reports/REPORT-CA36M.md`. New files only: `agda/clients/CA36M/`, `agda/test/refused/CA36M/`, `agda/ca36m/`, `agda/caf3/inventory/CA36M.tsv`, the report and this file.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. A safe bound from known first bits, an optional end and finitely many pages | `Partial.reserve` | `Worst.safe`, `safe-credit`; `Real.enough`; `Right.all-come`; `run.py check`, parts 1 and 2 |
| R2. Is it least for all consistent completions? | | `Worst.is-one`, `least`; for searches `Real.least-open`, `least-ended`; `Closed.at-the-desk`; `OneUnitLess` refused |
| R3. A worst completion, or the precise relaxation | | `Worst.is-filled`; `Same.quiet`, `long`; `Real.worst-open`, `worst-ended`. The relaxation: `Controls.answer-first`, `not-two`, `told-too-little` |
| R4. Empty and full prefixes | | `Worst.no-entries`, `all-known`; `Controls.nothing-known`, `all-known`, `end-not-told` |
| R5. Quota zero | | `Controls.quota-zero`; `run.py check`, part 1 |
| R6. Impossible endpoints | `Partial.from-end` | `Worst.no-such`; `Controls.impossible`; `EndTooEarly` refused; `run.py check`, part 1 |
| R7. Equal answer totals at different positions | | `Controls.same-totals`; `SameTotals` refused; `run.py check`, part 1 |
| R8. Charge for obtaining the prefix | `Partial.to-record` | `Controls.not-worth-it`, `worth-it`; `run.py check`, part 4, and `measure` |
| R9. Costly closed proofs in a leaf module that is still checked | `Closed` | in `ca36m/roots.txt` and the inventory; a broken copy was refused |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA36M/{Partial,Worst,Same,Real,Right,Controls,Closed}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA36M/Program` | Executable support | `--safe --cubical-compatible` | Characters and strings, and those of `CA35M.Program` |
| `ca36m/Main` | Driver | `--cubical-compatible` | Input and output, its only postulate |
| `test/refused/CA36M/*` | Refused, outside both | The core's | None |

`Partial` imports no proof. `Right` gets its statements from CA35M's `all-come` and `for-replies`.

## Manual checks

`python3 agda/ca36m/run.py check` and `measure`, by hand in the shell of `agda/toolchain.nix`. `agda/ca36m/recorded/` has the measurements. No time is a threshold.

## Decisions, and what was rejected

**Least among traces isn't yet least among searches (R2).** Not every list of bits is the trace of a search. So the claim was proved again for trees, where a client can tell apart only what it was told.

**The worst tree is made from the search itself (R3).** The first plan was to say which lists of bits are traces, and to build a tree for each. That needs a rule for how much is pending, and another one for each first limit. `Same.back` needs neither: it goes back from the places that are left, and any trees may be in them.

**The rest isn't written out as silent bits (R1).** `planned` counts it as a number, and `is-filled` proves that it's the same. With a cap of 10,000 the bits would be most of the work.

**An impossible end gives `nothing`, and not a credit (R6).** There is no search that fits, so any number would be right, and none would mean anything.

## Left open

Which ends are possible for a given beginning. The least room.
