# Step CA29T: the exact price of several draws (27 December)

Source: `doc/TASK-AGDA-CA29.md`, CA29T (PR 1148). Starting commit `49c4b2cda1e87a60350721feee195a0e01d9600d`, which has CA28C (PR 1146). Report `doc/reports/REPORT-CA29T.md`. New files only, under `agda/clients/CA29T/`, `agda/test/refused/CA29T/` and `agda/ca29t/`, with their lines in `agda/caf3/inventory/CA29T.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The exact residual worst path price for fresh disjoint `upTo` draws, forced in full | `Price.bill`; `Exact.exact-bill`; `Draws.prices-add-up`, `pair-price` | Agda; `run.py` |
| Additivity proved, or the missing evaluation premise | Both: `exact-bill` without a guard; `Exact.Reaches`, `reaches-exact`, `exact-reaches` with one | Agda; `run.py` |
| A selected early value, a decided continuation, an unreachable suffix, an unused draw | `Controls.value-selected`, `went-on`, `in-two-draws`, `unused-draw` | Agda; `run.py` |
| Broken by a shared key, and by stopping at a guard | `Controls.shared-key`, `guard-breaks`; `test/refused/CA29T/SharedKey`, `StopsEarly` | Agda |
| Distinguished from CA29S's sufficient certificate | The report, §6 | Reading |
| A smallest negative control and a passing neighbour | Three refused files, each with `accepted` | Agda |
| An independent model, inner work, seven interleaved rounds | Every path walked in Python; GHC's counts | `recorded.txt`, `measured.txt`, `raw.csv` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA29T/{Price,Exact,Draws,Controls}` | Verified core | None |
| `clients/CA29T/Program` | Executable support | `Char`, `String` for requests |
| `ca29t/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA29T/*` | Refused | None |

## Decisions, and what was rejected

**The premise asks for some path that pays all, and not for the one that goes on everywhere.** The first version named that path. It was sufficient, but `Controls.stopped` shows a guard that stops it and leaves the price as it is. The present premise is also necessary.

**The guard is part of the program, and full forcing is the guard `always`.** So one theorem covers both, and the difference between them is one premise.

**"Enough" is proved without any premise.** It needs only that a decision makes no draw dearer.

**The programs are chains of draws, and not whole queries.** The test of a query reads its numbers in its own way. For one query the whole tree is compared when compiled, and not proved.

## Left open

An exact price for draws with common keys, and for a draw whose range depends on an earlier value.
