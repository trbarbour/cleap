# Step CA22P: join the fee client with its certificate from the source (26 December)

Source: `doc/TASK-AGDA-CA22.md`, CA22P (PR 753), and Tim's yes of 26 December, 05:00 UTC. It waited for CA20M (PR 725) and CA21O (PR 732). It also uses CA21M's lazy walk (PR 780). Starting commit `3cbcb9a397470483571747086019cb140341c77d`, which has all three. Report `doc/reports/REPORT-CA22P.md`. New files only, under `agda/clients/CA22P/`, `agda/test/refused/CA22P/` and `agda/ca22p/`, with their lines in `agda/caf3/inventory/CA22P.tsv`. Shared modules, earlier studies, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The fee client's outcome and the generated source certificate | `Right.client-certified`, `page-source` | Agda, for all inputs |
| The arithmetic of the fee | `Right.page-pays`, `nothing-missing`, `above` | The same |
| The exact scope of each theorem | Report, section 2 | Their types |
| The ordered list at sufficient fuel | `Right.in-order` | The same |
| The direct status at all fuels | `Right.status-is`, `exactly-paid` | The same |
| Both sides of the price | `Controls.all`, `one-short`, `first-changes` | `refl`, compiled comparison |
| A fee above the target | `Controls.below-the-fee` | The same |
| The repeated y | `Controls.three`; refused file `PaidPerUse` | The same; Agda's error |
| A partial guard that needs the fallback | `Client.answered`, `Controls.fallback`, `no-fallback-wrong` | The same |
| Measure partial and full consumption | `COUNTED`, `TIMED` in `run.py` | `recorded.txt`, `raw.csv`, `memory.txt` |
| No extrapolation from `change` | Report, section 4 | Its own figures, which differ |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA22P/{Client,Right,Controls}` | Verified core | None |
| `clients/CA22P/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca22p/Main` | Outside both, input and output | Its postulate `each-line` |
| `test/refused/CA22P/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The page is the unit of every statement,** and not only the whole outcome. A caller who stops early gets the certificate, the arithmetic and the status for what they have.

**The choice between rule and fallback is one Boolean of the guard's sum,** CA20M's `asks-both`. It isn't a test at run time of target or bounds. `answered` takes it as an argument, so that the faulty client without the fallback can be written and refuted.

**The fallback stays CA20M's settled walk.** A lazy fallback would need a status of its own, and the measurements show that the reference is the faster fallback for this guard.

**The plain search was given a theorem (`plainly-same`)** when the measurements showed that it is the faster one for this query.

## Left open

A certificate from the source for the partial guard, whose outcome is only connected to its generated tree. Which search to use for a guard that isn't known beforehand.
