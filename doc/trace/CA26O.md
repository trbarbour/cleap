# Step CA26O: what the repaired key list keeps (26 December)

Source: `doc/TASK-AGDA-CA26.md`, CA26O (PR 975). It waited for CA25A (#938) and CA25B (#945). Starting commit `fe05b6a3d4f413ce1d04f068141838a0a3ec1e66`, which has both. Report `doc/reports/REPORT-CA26O.md`. New files only, under `agda/clients/CA26O/`, `agda/test/refused/CA26O/` and `agda/ca26o/`, with their lines in `agda/caf3/inventory/CA26O.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The repaired solver with the sum's evidence keeps what CA19F knows | `Right.nothing-lost` | Agda; refused `ShortKeepsToo` |
| Soundness for its actual skipped regions | `Behind.all-lost`, `lost-ends`; `Right.AnyList.sure` | Agda |
| The empty sum | `Right.empty-sum`; `Controls.empty`, `empty-skips` | Agda |
| Exact and improved replies separately | `Right.exact-reply`, `improved` | Agda; `run.py`, by evidence |
| The cost of recovering the first key | Three ways, counted and timed | `recorded.txt`, `measured.txt`; `Right.leader-right`; refused `FirstOfAll` |
| The cost of both indexes | Each index alone, both, and neither | The same |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA26O/{Behind,Use,Right,Controls}` | Verified core | None |
| `clients/CA26O/Program` | Executable support | `Char`, `String` for requests |
| `ca26o/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA26O/*` | Refused | None |

## Decisions, and what was rejected

**The evidence doesn't count the key in front.** Counting it would allow CA20F's proof as it is. But then a user with fuel for the sum alone could be told "unknown", and the improved reply would tell less.

**`Behind` repeats the walk of CA20F.Behind** with another account of the keys. CA20F's record ties that account to the solver's list, and changing it would touch a landed module.

**The first key is found in two ways**, by the user's choice of the index. The walk alone is simpler, but it is slow where keys come again.

## Left open

Whether the shorter list is offered by name. The question is Tim's.
