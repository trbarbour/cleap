# Step CA18C: a result of the lazy search that the caller can narrow (25 December)

Source: `doc/TASK-AGDA-CA18.md`, CA18C (PR 626). Report `doc/reports/REPORT-CA18C.md`. Starting commit `e246aad5c507151036597e348246ab60e8d795b5`. New files only, under `agda/clients/CA18C/`, `agda/test/refused/CA18C/` and `agda/ca18c/`, and `agda/caf3/inventory/CA18C.tsv`. It imports landed modules only: CA13H, CA15B, CA15D and the shared core. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. Partial decisions become a CA15D residual before projection | `Regions.region`, `translated` | `in-region`; the answer shows the whole row |
| R2. Both directions of row membership, and after a restriction | `Exact.member`, `member-restricted` | `rows-after`, `related` |
| R3. Tagged rows after refinement against expanding first and filtering | `Whole.whole` | `Spec`, which imports no store; `expanded-first` |
| R4. A permutation if the orders differ | Not needed: `below` puts the first bit under the others | `region-listed`; `other-order`, `FirstBitNewest` refused |
| R5. Alternative labels are preserved | `Entry`'s tags, `kept-tag` | `one-owner`, `one-tag` |
| R6. Failed and stopped regions apart | Four constructors of `Entry` | `four-kinds`; `StoppedAsFailed` refused |
| R7. A free hidden bit, a repeated lookup, a contradiction, a stop | `Controls`, sections 1, 3 and 4 | `rows-after`, `read-twice`, `then-kinds`, `going-on` |
| R8. Two alternatives with one visible result; three counts that differ | `both-x` | `three-counts`; `CompletionsAsDerivations` refused |
| R9. The failure when tags are merged before refinement | `merged` | `merged-too-early`, `lost-derivation`; `MergedTags` refused |
| R10. A stated common context | `Spec.Search` | Report, sections 2 and 6 |
| R11. A stop keeps what it owes | `stopped`'s last field, `onward` | `resumed`; `ForgottenCondition` refused |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA18C/{Spec,Regions,Exact,Whole,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA18C/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The first bit is the oldest unknown (R4).** The other way needs no function `below`, but its rows come in another order, and every theorem about lists would carry a permutation.

**The answer shows the hidden bits too (R1, R3).** An answer of the visible bits alone forgets which row it came from, so a tagged completion couldn't be read from it. The projection comes last, and `projected` says that nothing visible depends on when it is made.

**A contradiction is an entry, not a gap (R6).** Dropping it would make a refused success look like one that never was. A caller can then tell "the program failed" from "my conditions excluded it".

**The tag is what the path read, not a number (R5).** A position in the list changes when a stopped path goes on. The decisions don't change for a finished path, and they include the labels.

**Conditions are stored with a stopped path (R11).** Pushing them into its program would need a program for each condition. Stored, they are told once the path has an answer.
