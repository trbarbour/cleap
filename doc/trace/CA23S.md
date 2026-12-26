# Step CA23S: how many distinct tuples there can be (26 December)

Source: `doc/TASK-AGDA-CA23.md`, CA23S (PR 813). Report `doc/reports/REPORT-CA23S.md`. Starting commit `d8c2ab9fd35b135aa2d2966831b44b7963374168`, since the step needs CA21J. New files only, under `agda/clients/CA23S/`, `agda/test/refused/CA23S/` and `agda/ca23s/`, and `agda/caf3/inventory/CA23S.tsv`. It imports landed modules only: CA13H, CA15B, CA15C, CA15D, CA18C, CA19C, CA19D, CA20E, CA21J and the shared core. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. The missing length result, from persistence and distinctness | `Lists.no-longer`, `Order.part-of` | `most`, `most-later`, `grown`, `length-grows`, `same-length` |
| R2. The attainable universe, from repeated coordinates and presets | `Universe.universe` | `universe-exact`; `twice`, `given-x`, `linked`; `PresetForgotten` refused |
| R3. Completeness at its size, also at a cut | `saturated`, `saturated-stays` | `full-at-cut`, `twice-at-cut`, `given-at-cut`, `nothing-can`; `NotYetFull` refused |
| R4. When counting all bit strings is a loose bound | `loose`, `tight`, `repeated`, `preset`, `different`, `determined` | `twice-loose`, `never-four`; `AllStringsNeeded` refused |
| R5. Earlier insertions on refinement | `number-grows`, `numbers-ordered` | `inserted`, `renumbered`, `not-by-place`; `PlaceKept` refused |
| R6. A witness for each tuple is kept | `Entry`, `refine` | `kept`, `witness-kept`; `WitnessFoundAgain` refused |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA23S/{Lists,Universe,Order,Exact,Bounds,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA23S/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The universe is CA21J's readout of a free alternative (R2).** The other way was a table of the coordinates that repeat or are preset. It would need its own proof, and it couldn't treat equalities between names without being a solver.

**Lists in the same order, besides the counting argument (R1).** Counting gives lengths only. The readout's order is fixed by the bits, and with that one induction gives lengths, equal lists and places together.

**The value is the tuple's name (R5).** A number of its own for each tuple, given in the order of arrival, would also be stable, but it would have to be stored and says nothing that the value doesn't.

**The old witness is carried along (R6).** Asking CA21J again would also give a witness, but another one.
