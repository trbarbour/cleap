# Step CA15D: an answer that still has open unknowns (25 December)

Source: `doc/TASK-AGDA-CLP.md`, CA15D (PR 559). Report `doc/reports/REPORT-CA15D.md`. Work began at the brief's fixed base `202c918` and was moved to main at `f0a3889` before the first commit, for the live audit gate. New files only, under `agda/clients/CA15D/`, `agda/test/refused/CA15D/` and `agda/ca15d/`, and `agda/caf3/inventory/CA15D.tsv`. It imports landed modules only (CA13H and the shared core), and nothing of CA15B, C or E. Shared modules, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. A private answer: visible expression, private context, residual store | `Answer.Answer` | Its type; `GiversUnknown` refused |
| R2. One valuation for all components | `Exact.Instance`, `Rows.read` | `recovers`, `no-recovery`; `IndependentBits` refused |
| R3. A nontrivial refinement, and a composition with new private unknowns | `refine`, `andThen` | `narrowed-twice`, `added`, `all-steps` |
| R4. Soundness and coverage against independent rows | `run-lists`, `refine-lists`, `then-lists`, `whole` | `Rows`, which imports no update of the store |
| R5. A confirmed answer isn't empty | `occupied` | The type of `one` |
| R6. Refinement is conjunction before the readout | `refined`, `refused`, `refine-lists` | `narrowed-twice` |
| R7. A symbolic path without listing rows between calls | `Answer` lists nothing | `many-narrowed`, 60 open bits |
| R8. `(u , u)`, the second constrained, the first recovered | `sure`, `certain` | `recovers` |
| R9. Independent bits, sharing on purpose, capture of a name, two completions of one pair | `Controls`, sections 1 to 3 | `no-recovery`, `shared`, `captured`, `two-completions`; `CapturedName` refused |
| R10. Hide only what the caller no longer sees | `drop`, `dropped` | `kept`; `hidden-early`, `HiddenTooEarly` refused |
| R11. What projection forgets | `dropped-lists` | `forgotten`; `DroppedCompletion` refused |
| R12. A stopped run keeps its obligations | `Narrowed.owing`, `narrowed`, `resumed` | `stopped`, `resumed-both`; `StoppedIsNoVerdict` refused |
| R13. A caller that tells the relation from one witness | `sure`, `witness` | `selected`, `too-certain`; `SelectedWitness` refused |
| R14. What a bag collector needs besides | Report, section 5 | `not-derivations` |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA15D/{Rows,Answer,Exact,Listed,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA15D/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**Private unknowns are positions, not names (R1, R3).** With names, going on needs a supply of new ones and a proof that they are new. With positions the new ones go on top, and the bits given are the only old ones that a continuation can mention.

**An answer can't hold a contradiction (R5).** A store with a flag for it would make "confirmed" a condition to check at each use. CA13H's store always has a model, so `Maybe` says it once.

**A continuation is solved once, before it is used (R3, R7).** What it knows of the bits given is a part of its store and is told to the answer's store. Solving the two problems together again would also be right, but would keep every old constraint.

**Two sets of theorems (R4, R6).** Equal instances are enough for a caller that asks what is possible. Equal lists are needed for one that counts, and only they show what `drop` forgets.

**`drop` changes nothing if it can't remove the unknown (R10).** It could report failure instead. An answer that is only larger than needed is still right, so the caller has nothing to decide.

**No general normal form (R10).** Removing an unknown below others needs a renaming of the store above it. No example of the brief needs that.
