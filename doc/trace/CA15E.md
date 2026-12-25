# Step CA15E: skip a subtree that a solver refutes (25 December)

Source: `doc/TASK-AGDA-CLP.md`, CA15E (PR 559). The brief names the base `202c9188`. The coordinator asked for current `main`, so the starting commit is `b1fc737543197f3390d67f5dbb8ee03cb0d961fe`. Report `doc/reports/REPORT-CA15E.md`. New files only, under `agda/clients/CA15E/`, `agda/test/refused/CA15E/` and `agda/ca15e/`, with their lines in `agda/caf3/inventory/CA15E.tsv`. The runtime, CA13H, shared modules, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A finite tree fragment with conjunctions of CA13H's atoms as guards | `Source.Program`, `tree` | `justified`, `closed` |
| An independent meaning of a branch under its incoming decisions | `Way`, `Possible` | `meaning`, in both directions |
| Every successful derivation induces a satisfying extension | `Source.satisfies` | `assign`, `ways` |
| Only then skip, by a checked contradiction | `Prune.enterC` | `refuted-barren` |
| Unsupported and stopped checks stay on the reference path, obligations kept | `other`; `Known.owed` | `unsupported`, `stopped-chain`, `stopped-loop`; refused `StoppedCheck` |
| The success observation is preserved | `same-answers` | `replay.py compare`; faults |
| A structural measure of the work avoided | `visits`, `spared` | `work-splits`; `recorded/count.txt` |
| An alias chain; a satisfiable sibling with a duplicate; a repeated key; a stopped check that the rest decides | `Controls` 1 to 4 | By `refl` |
| Zero fuel: a fresh draw and an impossible guard, against failure | `at-zero`, `zero-report` | By `refl` |
| The reference cut kept by separate evidence, or a separate verdict | Both: `ample` with `enough`; `Report.skipped` | `status-right`, `same-outcome`; refused `StatusFromRefutation`, `TooLittleFuel` |
| Constraint budget and search fuel apart | `k` and `m` | Every theorem holds for all pairs |
| Why a certificate can't change the status | `no-status` | The proof |
| The next proof before adoption | Report, section 9 | |
| What the hybrid search would need (coordinator) | Report, section 7 | Not proved |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA15E/{Assignments,Prune,Sound,Settled,Source,Controls}` | Verified core | None |
| `test/refused/CA15E/*` | Refused | None |

## Decisions, and what was rejected

**Hints on a tree, and the source language apart.** The proof of pruning needs only that a hint is true of every success. Tying it to one language would have hidden this premise.

**Guards are announced ahead of the draws.** The first version put a hint where the guard stands. It was right and saved almost nothing, since a test that reads its unknowns one by one stops at the first contradiction by itself. The counts showed this.

**Constraints aren't collected through a `draw` with different branches.** That needs what both branches have in common, and a decidable equality of constraints. Each branch announces its own.

**The skipped subtree is in the report, and not only its status.** A client can settle it later, or never. A flag "something was skipped" would not let it.

**The report doesn't say "exhausted" when no answers are left.** That would be a true statement about answers under the name of another one.

**No hypothesis on distinct keys.** An assignment gives bits to keys, and the row is read off from it. So the needed direction holds for any keys.

**Soundness by total assignments, and not by following the search's path.** What the solver knows is then a property of one assignment, and stays true along the path.

**No compiled program.** The brief prefers proofs, and the counts say where compiling would be worth it.

## Left open

Hints from generated programs. A closer count of the unknowns that a subtree can read. The hybrid search. Time and memory.
