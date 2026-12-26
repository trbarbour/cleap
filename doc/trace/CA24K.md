# Step CA24K: the number of possible tuples, without listing rows (26 December)

Source: `doc/TASK-AGDA-CA24.md`, CA24K (PR 866). Report `doc/reports/REPORT-CA24K.md`. Starting commit `01be3ec847ba15075c2f918e327ed5881e20bc81`. New files only, under `agda/clients/CA24K/`, `agda/test/refused/CA24K/` and `agda/ca24k/`, and `agda/caf3/inventory/CA24K.tsv`. It imports landed modules only: CA13H, CA15B, CA15C, CA15D, CA18C, CA18H, CA19D, CA20E, CA21J and the shared core. Those, `check.sh`, CI and the pin are unchanged. Nothing comes from CA23S.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. The number of free classes that the selected tuple can see, without listing rows | `Classes.classes`, `free-classes` | `image-size`; `wide` |
| R2. Zero tuples under inconsistent conditions, else two to this power | `power` | `free-number`, `none-left`; `contradictory`; `EmptyAsOne` refused |
| R3. Equalities through names that aren't selected | CA13H's store, and `older` | `through-b`; `CoordinatesCounted` refused |
| R4. Duplicated coordinates and the empty projection | `mentions` | `plain`, `no-coordinate` |
| R5. A program that admits fewer tuples | `at-most` is a bound | `fewer`; `BoundAsNumber` refused |
| R6. Compared with explicit small universes | `Controls.by-rows` | `all-small`, `listed-too` |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA24K/{Classes,Image,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `test/refused/CA24K/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The store is gone through name by name (R1).** The other way was to reduce each coordinate to its last free name and to count different ones. That needs a comparison of names and a list of those seen, and its proof would need the same doubling argument.

**The proof makes the list of tuples, the program doesn't (R2).** Counting without any list would need a notion of size for a set of tuples. The list is the shortest one.

**Conditions on all names (R3).** The caller's conditions speak of the visible names only. The program takes them over all names, so that conditions on common bits could be added.
