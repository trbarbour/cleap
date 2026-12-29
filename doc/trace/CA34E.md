# Step CA34E: blocks are closed, and where the interval for four of them ends (29 December)

Source: `doc/TASK-AGDA-CA34.md`, CA34E (PR 1439), and Tim's request of 29 December, 18:35 UTC. Base `792233c37b65f754441c27bf58c994f6867b4e09`. Report `doc/reports/REPORT-CA34E.md`. New files only, under `agda/clients/CA34E/`, `agda/test/refused/CA34E/` and `agda/ca34e/`, with their lines in `agda/caf3/inventory/CA34E.tsv`. CA27F, CA33E, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Closure of a CA27F block's shown tuples | `Closed.block-closed` | `run.py`: 2,100 random blocks |
| Witnesses for hidden names | The three rows of all names are added | `with-hidden` |
| Reversals of sign | `Closed.sat-closed`, for `≢` | `with-hidden`; refused `TwoRows` |
| The singleton injection | `Four.into-alone`, `injective`, `singleton` | `just-holds`, `needs-both`; refused `NoSecondTriple` |
| CA33E's zero when every triple is inhabited | `Four.zero-open`, `Right.block-zero`, from `upper-limit` | `run.py`: 316,251 families |
| The four unrestricted sets in `forced-none` | | `open-sets`, `not-closed`, `not-of-blocks`; refused `ForcedZero` |
| Both parity families | | `parity`, `just-holds` |
| Closure of an image apart from that of a union | `block-closed` is for one block | `union-not-closed` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA34E/{Closed,Four,Right,Controls}` | Verified core | None |
| `test/refused/CA34E/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The bound is proved for the elements of the third triple that aren't in all four,** and not only for the case that nothing is in all four. The construction is the same, and it gives the upper limit for every family. Rejected: the statement of the review alone, which would only settle the end at 0.

**The operation has three laws, and no bits, in `Four`.** Each argument can be found again from the result and the other two. Rejected: a proof about rows, which would hide that nothing else is used.

**The smallest triple is shown to satisfy CA33E's fourteen inequalities.** Then CA33E's own theorem places it in the interval. Rejected: a second proof about the largest and smallest of lists.

**The proof for one member is used for all four,** with its pairs in another order. Rejected: four proofs.

**No filter.** The room of a block can't lower the limit (report, section 1). A hand proof and a program had said this before the step began, and now it is a theorem for this end.

## Left open

Whether a test on sizes can raise the lower limit or remove 0: CA34R. Families of five blocks.
