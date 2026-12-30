# Step CA25Q: paths and evidence in the compressed store (26 December)

Source: the brief CA25Q in `doc/TASK-AGDA-CA25.md` (PR 927), which waits for CA24D. Base `89dd143eadc037bc80fc0351739eb2619116ef57`, which has it (PR 900) and CA24C (PR 886). Report `doc/reports/REPORT-CA25Q.md`. New files only: `agda/clients/CA25Q/`, `agda/test/refused/CA25Q/`, `agda/ca25q/`, `agda/caf3/inventory/CA25Q.tsv`, the report and this page. It imports landed modules only.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. Labelled notes of the compressed store belong to source derivations | `Compressed.evidence-of`, `labelled-notes`, `goes-on` | The proofs, for either store |
| R2. By CA24C | `notes-alike`, `search-difference`, `no-difference`, `told-apart` | Used in `Compressed`; nothing about stores is proved again |
| R3. The bounded comparison for one compiled program | `same-evidence`, `same-labels`, `no-caller`, `first-other-evidence` | The proofs; `Controls.other-evidence`, `one-place` |
| R4. Two compilations by evidence | `Forms.same-stretch`, `equally-many` | The proofs; `Doubled.doubled-order`; `Controls.same-answers` |
| R5. Why raw path equality fails | The doubled form | `Controls.other-paths`; `PathsAcross` refused |
| R6. Silent decisions | Notes have each transition | `Controls.first-form`, `other-transitions`; `OneBudget` refused |
| R7. Repeated equal returns | `draws` finds (2 , 0) more than once | `Controls.equal-returns`, `their-labels`; `EqualValues` refused |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA25Q/*` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA25Q/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**Reuse CA24D's evidence as it is (R1).** It is about the list. By CA24C a store's notes are those of the list beside it, so the same trace serves both stores. A second construction on compressed paths would have needed a proof that the two agree.

**Answers across forms, and not transitions (R4).** Forms make different transitions without an answer, so a common budget means nothing. The number of answers does.

**The order of the evidence is an assumption, with a proof for one family (R4).** To claim it for all certified trees would be more than a certificate says. To leave it out would leave only a comparison of whole searches.

**The doubled form is defined again (R4).** CA24D's `repeated` has its proof inside a local function that no other module can name. The tree is CA24D's `again`, and only the proof that it has the same derivations is written again.

**`evidence-of` is opaque.** Its properties are all that is used, and Agda ran out of memory without this.

## Left open

See the report, section 5.

**30 December, with the change to eleven study jobs (`doc/trace/CAF6.md`).** `same-answers` took 309 seconds, because Agda computed with `draws` to compare its two sides. It now applies `same-for-any`, the same fact for any program. The statement is unchanged, and `Controls` takes 6 seconds.
