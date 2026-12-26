# Step CA24M: what settlement costs (26 December)

Source: `doc/TASK-AGDA-CA24.md`, CA24M (PR 866). Starting commit `01be3ec847ba15075c2f918e327ed5881e20bc81`. Report `doc/reports/REPORT-CA24M.md`. New files only, under `agda/clients/CA24M/`, `agda/test/refused/CA24M/` and `agda/ca24m/`, with their lines in `agda/caf3/inventory/CA24M.tsv`. CA15E, CA18B, CA19F, CA20F, the runtime, the generator, shared modules, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Instrument the landed CA19F and CA20F routes on matched inputs | `Settle.quick-of`, `whole-of`, for either client; GHC's counters on the generated code | The runner asks each query of all four clients |
| A common outcome comparison at their existing interface | On `ask-quick` and `ask` as landed: `Right.answers-of`, `verdict-of`, `outcome-of` | `same-answers`, `same-outcome`, `no-contradiction`, for every offer, supply, environment, budget and fuel |
| Answers, quick verdict, reason and settlement recorded separately | Demands `a`, `j`, `q`, `o` | `recorded.txt`, `measured.txt` |
| No skip, all refuted, no evidence, inadequate fuel, repeated keys, a skipped subtree that cuts | `run.py`, `CASES`; `Controls`, `nothing-skipped`, `wider-again`, `repeated`, `hidden-cut` | Closed cases, the comparison and the counts |
| Count the searches repeated when settling after a quick verdict | `Settle.asks-again` against `one-report`, with `again-status`, `one-status` | The runner demands the exact number of reports and nodes |
| A baseline that can be reproduced and doesn't need CA23Q | `run.py`, `raw.csv` | The base commit doesn't have CA23Q |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA24M/{Settle,Right,Controls}` | Verified core | None |
| `clients/CA24M/Program` | Executable support | `Char`, `String` for requests |
| `ca24m/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA24M/*` | Refused | None |

## Decisions, and what was rejected

**CA19F's `not-known` is shown as CA20F's "too little fuel".** CA19F gives no reason. It always counts keys, so this is the only one it can have. The theorem on verdicts speaks of known ones only, and needs no such reading.

**Two protocols for the status.** `asks-again` is what a user of the landed functions has to write: a quick question, and then `ask`. `one-report` shares the report between both. The difference between them is the repetition that the brief asks for.

**The landed functions aren't repaired here**, although CA19F makes a report for each part. The baseline is of what is on main.

**The tree is written once more in the runner.** Step CA18B's account begins every search at the root. A settling search begins inside the tree, so the account has to hold the skipped subtree.

**The search without a package is measured beside the clients.** Someone who always needs the status has it as an alternative.

## Left open

The same comparison for CA23Q's route behind CA19F's interface (CA24P). Whether CA19F's package should change (Tim).
