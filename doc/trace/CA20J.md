# Step CA20J: the smallest checkpoint for an exact continuation (26 December)

Source: the brief CA20J in `doc/TASK-AGDA-CA20.md`. Base `790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54`. Report `doc/reports/REPORT-CA20J.md`. New files only: `agda/clients/CA20J/`, `agda/test/refused/CA20J/`, `agda/ca20j/roots.txt`, `agda/caf3/inventory/CA20J.tsv`, the report and this page. It imports landed modules only.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| R1. The served pair from tree, first limit and transitions spent, by CA19J's `serve-is` | `Checkpoint.restored` | `Controls.failures-show`; `Quotas` refused |
| R2. At most T answers after T transitions | `Checkpoint.to-the-last`, `delivered` | `around-an-answer` |
| R3. Public replay with demand T + 1 and quota T | `one-more`; demand T is enough too, `restored` | The same |
| R4. All later replies agree | `goes-on` | `one-further`, `failures-show` |
| R5. Sufficiency kept apart from minimality | `needed`, from `Remaining.ends`, `Ends-once` and `serve-ends` | `after-the-last`; `CountOnly` refused |
| R6. Empty history, zero work, duplicates, exhausted suffix, unpaid failures, one step either side of an answer | `no-work`, `from-0`, `sevens`, `after-the-last`, `failures-count`, `around-an-answer`, `one-further` | By computing the session |
| R7. A counterexample to submitted quotas | `quotas-too-many`, `quotas-unnoticed` | `Quotas` refused |
| R8. What can be validated of an arbitrary number | `resume`, `resumed-real`, `resumed-history`, `refused-other`, `real` | `the-last-one` |
| R9. The query identity that must go with it | The tree and the first limit are indices of `Checkpoint` | `another-query`; `OtherLimit` refused |

## Audit classes and dependencies

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA20J/{Remaining,Checkpoint,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA20J/*` | Refused, outside both | The core's | None |

`Remaining` rests on CA14G's `Machine` and `Demand`, CA11J's `Rounds` and `RoundsCertified`, and CA19J's `Runs`. `Checkpoint` adds nothing else.

## Decisions, and what was rejected

**Minimal means determined by later replies (R5).** The other reading, that no field can be deleted, is weak: another encoding could still be smaller. `needed` speaks about anything a client may keep, of any type.

**What is left, not what the states look like (R5).** To show that two states differ one would compare subtrees. The number of transitions left is unique, and the status of a reply shows it.

**A bound that goes down, not CA14G's `in-reach`.** `in-reach` says when all answers up to a price are found. That a search is over needs the failures too.

**Demand T, not T + 1 (R3).** The planning probe proves it for T + 1. Both are cases of `to-the-last`, which holds for any demand of at least T.

**The last transition made apart (R8).** After all T transitions the end looks the same as after more. One transition earlier it doesn't. So `resume` repeats no work for its check.

**The first limit as an index beside the tree (R9).** CA19J has it as data. Here the brief fixes it, and a wrong one is as bad as a wrong tree.

## Left open

Reporting the number from the request itself is CA20I. The compressed stores are CA20K. What a client needs that never looks at the status.
