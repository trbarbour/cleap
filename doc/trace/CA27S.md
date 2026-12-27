# Step CA27S: generated 2x + 3y from a prepared line, under many grants (27 December)

Source: `doc/TASK-AGDA-CA27.md`, CA27S (PR 1016), and Tim's request of 27 December, 01:54 UTC. Starting commit `73dbf3ae2cf5d35c39f2c5f4be0ad9861edc186f`, the first `main` seen with both premises: CA26L (PR 995) and CA26S (PR 1010). Report `doc/reports/REPORT-CA27S.md`. New files only, under `agda/clients/CA27S/`, `agda/test/refused/CA27S/` and `agda/ca27s/`, with their lines in `agda/caf3/inventory/CA27S.tsv`. Shared modules, earlier studies, the generator, `check.sh`, CI and the pin are unchanged. No other CA27 step is imported.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Generated 2x + 3y payment connected to a prepared line | `Generated.payments-line`, `offer-listed`, `at-fuel` | Agda, for every target, bounds and fuel |
| Many fuel increases | `Right.follow-right`; `Generated.after-grants` | Agda, for every list of grants |
| A closed state transition that keeps the split for the next update | `State.Held`, `extend`; `Right.runs-grow`, `take-right`, `step-right` | Agda, for all worths above 0; refused `StaleSplit`, `UncappedStart` |
| The generated order | `Generated.at-fuel`, `only-behind` | Agda, for all three forms of the query |
| Reversed draws | `State.Reading`; `Right.rows-down`; `Controls.reversed-grants`, `always-behind` | Agda; `refl` |
| Tied prices, empty and singleton lines | `Controls.tie`, `empty`, `single` | `refl` |
| Three consecutive extensions | `Controls.three-grants`, and every case above | `refl` |
| Rising, falling and level prices apart (review) | `Right.middle-inside`; `Controls.falling`, `level` | Agda; `refl` |
| Compiled step searches counted, preparation shared | `Generated.line-kept`; `ENTERED` in `run.py`, which fails unless the tests are those of one preparation | Agda; `recorded.txt` |
| An independent model | `solved`, `session_fits` in `run.py` | `recorded.txt` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA27S/{State,Right,Generated,Controls}` | Verified core | None |
| `clients/CA27S/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca27s/Main` | Outside both, input and output | Its postulate `each-line` |
| `test/refused/CA27S/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**Three runs, and each only grows.** CA26S's update has a case for each slope and returns one plain list, which can't be updated again for a level price. Runs of point numbers need no case for the slope: what is new is what the new run has before and after the old one.

**The state holds numbers and no rows.** So a step costs one split and the new rows. The client can keep the rows, or read them from the runs again.

**One prepared line for both draw orders.** The search with the coin of 3 first is read from the other end. Preparing `prepare 2 1` for it was rejected, since that would be a second line to keep.

**The session is a plain record with a theorem about it,** and not a type indexed by its history. The invariant would be a field that compiled code carries along.

## Left open

The first search by Euclid's algorithm (CA26S). A least state for the client; for these two worths one plain list is enough (`only-behind`).
