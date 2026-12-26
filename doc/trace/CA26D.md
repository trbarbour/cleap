# Step CA26D: count only distinct extensions of one block (26 December)

Source: `doc/TASK-AGDA-CA26.md`, CA26D (PR 975). Report `doc/reports/REPORT-CA26D.md`. Starting commit `aa683e364f5bcb4fb99c9f21cb377e7c0590e88b`. New files only, under `agda/clients/CA26D/`, `agda/test/refused/CA26D/` and `agda/ca26d/`, and `agda/caf3/inventory/CA26D.tsv`. It imports landed modules only: CA12D (support), CA13H, CA14C, CA15A to CA15D, CA18D, CA19B, CA19E, CA20C, CA21J, CA23F, CA24K and the shared core. Those, `check.sh`, CI and the pin are unchanged. The pending CA25D isn't used.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. CA19B's `told` and CA24K's projection, for chosen positions of a block | `Count.block-store`, `aged-choice`, `different-tuples` | `picked-aged`; `KeysForgotten` refused |
| R2. The cardinality of the image of consistent winning rows, without listing them | `Count.different-tuples` | `number-exact`, `any-list`, `tuple-exact`, `paid-search`, `stopped-search` |
| R3. External multiplicity apart from distinct tuples | `Count.Factors`, `tuples`, `solutions`, `assignments` | `same-number`, `solutions-exact`, `assignments-exact`; `outside-keys`; `OutsideCounted` refused |
| R4. Contradiction, empty selection, repeated keys, hidden equalities, complements, a free unselected bit | `Controls` | `contradiction`, `nothing-chosen`, `repeated`, `through-hidden`, `complement`, `unselected`; `ContradictionAsOne`, `CoordinatesCounted` refused |
| R5. Comparison with exhaustive deduplication on small blocks | `Listed.different` | `number-exact`; `ca26d/run.py`, `recorded.txt` |
| R6. The number of solver starts | One call of `block-store` | `ca26d/run.py`, `recorded.txt`, `times.txt` |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA26D/{Count,Listed,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA26D/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings |
| `ca26d/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA26D/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The walk is CA24K's own (R1).** Only the store is another one. So its theorem about the image holds as it stands, and what is proved here is that the store's names and the block's positions show the same.

**The specification is a list that keeps each tuple once (R2).** It doesn't mention the store. `any-list` says that every other list with each tuple once is as long, so nothing depends on how it is made.

**Three exponents and factors, not three numbers (R3).** The walk gives the classes that the tuple shows and those that it doesn't, and the request gives the factor of the keys that the block doesn't draw. The number of tuples can't pick up the others by mistake.

**Powers by doubling once (R2).** CA24K's `twice^` makes each half anew when compiled, so it takes as many additions as its result says. The new `double^` takes as many steps as its argument, and is proved equal.

**No claim for each single tuple (R3).** That each tuple has the same number of solutions is part of CA26T.
