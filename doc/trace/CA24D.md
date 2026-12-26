# Step CA24D: origin labels and source evidence (26 December)

Source: the brief CA24D in `doc/TASK-AGDA-CA24.md` (PR 866). Base `01be3ec847ba15075c2f918e327ed5881e20bc81`. Report `doc/reports/REPORT-CA24D.md`. New files only: `agda/clients/CA24D/`, `agda/test/refused/CA24D/`, `agda/ca24d/roots.txt`, `agda/caf3/inventory/CA24D.tsv`, the report and this page. It imports landed modules only.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. The labelled trace mapped to actual source derivations, or a precise projection of them | `Projection.label`, `Notes.evidence` | `as-labelled`, `stretch`, `evidence-once` |
| R2. On a landed certified program with repeated answers | All proofs are for any `Linked` program; `draws` in `Controls` | `Controls.two-then-three`, `their-paths` |
| R3. Erasure | `Pages.erased-page`, `Notes.erased-notes`, `as-plain` | The proofs; `Controls.values-only` |
| R4. Preservation through a split request schedule | `Pages.next-page`, with either store | The proof; `Controls.two-then-three`; `Exchanged` refused |
| R5. Two occurrences that a reader of values can't distinguish | `Controls.same-answer`, `other-label`, `other-evidence`, `no-function` | By computing; `OnePath` refused |
| R6. Do different paths imply different source witnesses? | `Projection.path-once` and that `path-of` is a function: yes, both ways, in one program | The proofs; `Pages.one-place` |
| R7. Administrative branches restrict the claim | `Compiled.repeated`, `idle-choice`, `Controls.longer`, `never` | The proofs; `OtherForm` refused |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA24D/{Projection,Pages,Notes,Compiled,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA24D/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The evidence in the notes, not beside them (R1).** A statement by position alone would leave the silent transitions and the status out. `Evidence-notes` has the same shape as the labelled notes, with a derivation where they have a path.

**One order for both sides (R1, R4).** CA17A's order gives the answers of any tree, also of the labelled one. Its marks commute with sorting. So the labelled answers are the certificate's evidence in the same order, and a second page needs only a count of the first. Following the machine transition by transition was rejected as a second proof of the same order.

**`again` rather than a program of our own (R7).** Making each choice twice works for each certified program and is certified again for the same source. So the other path isn't an effect of a tree made for the purpose. `longer` shows that generated code has such choices.

## Left open

Nothing.
