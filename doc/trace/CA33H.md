# Step CA33H: kept branches that nobody uses give way (29 December)

Source: `doc/TASK-AGDA-CA33.md`, CA33H (PR 1378), section 6 of `doc/reports/REPORT-CA32H.md`, and Tim's request of 29 December, 00:10 UTC. Starting commit `5a3df3da925f27308e7ec899c02aec2e32423e3e`. Report `doc/reports/REPORT-CA33H.md`. New files only, under `agda/clients/CA33H/`, `agda/test/refused/CA33H/` and `agda/ca33h/`, with their lines in `agda/caf3/inventory/CA33H.tsv`. CA27P, CA30H, CA31H, CA31T, CA32H, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A bounded replacement policy for branches that stop being used | `Policy.renewed`, `Pages.replacing-pages` | `renewed-used`, `carried`; `one-way` |
| Equal to the selector without kept levels, for any chunks | `with-replacement` | `replacement-exact`, `replacing-exact`, Agda |
| Keep the structural bound or state a new one | CA32H's type, and the uses in the window | `by-type`; `few-after`, reached in `limit-reached` |
| A moving window, distant regions in turn, one isolated rank | `run.py`, `loads` | `recorded.txt`, `times.txt`; `one-way`, `in-turn`, `far-row` |
| Compared with two following levels and with none, the same numbers asked | Engines `u` and `i` of `run.py` | every output compared |
| The decision is charged | Comparisons and counted uses | `recorded.txt`, columns "choice" and "used" |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA33H/{Policy,Pages,Exact,Controls}` | Verified core | None |
| `clients/CA33H/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca33h/Main` | Outside both, input and output | Its postulate for input and output |
| `test/refused/CA33H/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**Use is counted in a window of numbers, not in the tree.** So the tree is a function of its last state and the window, and the limit can be stated by the window alone. Rejected: a time of last use at each branch. It needs a new type of tree, a clock and a proof that both agree.

**CA32H's tree type stays.** Its reader, its relation `Fits` and its limits hold for the new trees without a new proof.

**A half goes when it isn't used, not when room is needed.** Rejected: to drop only when no level is free. The size would then depend on `d` alone and not on what is asked now.

**The numbers `w` and `u` are free.** Exactness holds for all, so a caller can choose them by measuring. Rejected: fixed ones, since the best window depends on how soon a region comes back.

**A dropped half takes the list at its level with it.** That is what makes the lists shorter, and it costs work when the region moves on. Both are in the report.

## Left open

Lists on passed levels, and a window that adapts.
