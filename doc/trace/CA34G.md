# Step CA34G: a forest for each term (29 December)

Source: `doc/TASK-AGDA-CA34.md`, CA34G (PR 1439). Report `doc/reports/REPORT-CA34G.md`. Starting commit `792233c37b65f754441c27bf58c994f6867b4e09`. New files only, under `agda/clients/CA34G/`, `agda/test/refused/CA34G/` and `agda/ca34g/`, and `agda/caf3/inventory/CA34G.tsv`. The step imports landed modules only. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. One shared forest against a forest for each term of CA33G | `Forests.shared`, `separate` | `one-plan`; engines `s`, `o` |
| R2. The same measured intersections for both | `measured`: one table, an entry for each two and each three blocks with a number for each term | `pair-right`, `triple-right`; `recorded.txt`: as many blocks solved for `v` as for `u` |
| R3. The sum of valid term bounds encloses the mass | `for-each`, `_and_` | `ENCLOSES`, for every way |
| R4. The better bound in each direction | `better`, `both` | `both-within`; `lower-is-worse` shows why it is needed |
| R5. Overlapping terms, a zero term, two terms on different edges | Blocks of two bits | `overlapping`, `with-nought`, `different-edges`, `no-single-forest` |
| R6. Extra traversals counted | Engines `u`, `v`, `s`, `c`, `o`, `b` | `recorded.txt`: readings of the table and steps along edges |
| R7. Where a tighter interval costs more than listing | Engine `e`, 4 to 10 positions | `times.txt` |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA34G/{Forests,Exact,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA34G/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings |
| `ca34g/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA34G/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**A table that fills itself (R2).** Its entries are computed when they are first read, and it is a plain value. A store of solved triples that is handed on, as in CA30R's ledger, would do the same with a state and an order of steps to prove things about.

**Any order of members can be read (R2).** Each forest has an order of its own, so a triple is asked for in different orders. Entries for equal members are there too, since then the theorem about the table needs no condition.

**CA30E's way to the heaviest forest, and not each member's heaviest earlier neighbour (R1).** The second is shorter and is the best only for the order that the blocks happen to have. With CA30E's the theorem covers every order and forest.

**The test stays a condition of the comparison only (R3).** That the limits hold needs no test. That the separate forests are never above needs CA30E's, which said yes in every case that was run.

**The better limit is taken in each term, and not of the two sums (R4).** That is never worse and costs the same.

**No way is chosen for the caller.** The report says when which one pays.
