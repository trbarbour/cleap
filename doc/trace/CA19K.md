# Step CA19K: measure interrupted reopens (25 December)

Source: `doc/TASK-AGDA-CA19.md`, CA19K (PR 653). Starting commit `c353322ba229bb862f5ac0eda121e833d5f614bd`. Report `doc/reports/REPORT-CA19K.md`. New files only, under `agda/clients/CA19K/`, `agda/test/refused/CA19K/` and `agda/ca19k/`, with their lines in `agda/caf3/inventory/CA19K.tsv`. CA17B, CA17D, CA18F, the runtime, shared modules, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A private client with a forced summary of replies | `Client.Summed.once`, `summarise`; `ca19k/Timed.agda` reads each text to its end | A checksum of all replies in each timed run |
| List and compressed results against the landed microstep relation | `Right.same-reports`, from CA18F's `from-root` | For all trees and requests; `run.py`: 33,101 compiled sessions against an account of its own |
| A wide frontier in one request and in small ones | `run.py measure`, 8,192 waiting choices, requests of 10, 100, 1,000 and all microsteps | `raw.csv` |
| Longest request, total time, allocation, live data | `run.py measure`, `memory` | `raw.csv`, report section 5 |
| Deep shared keys and early splits | CA17D's brooms `close`, `deep` and `wide` | The same |
| Pauses before, during and after the transfer | `Controls.pauses`; in `run.py` a pause after every microstep of the small trees, and the variant `pauses` | By `refl`; compared; timed |
| Old atomic work only at translated quotas | `run.py`: `translated`, and the variant with the same replies | The replies are compared before the times |
| Where the upper bound changes a reply | `Controls.bound-changes`, one choice | By `refl`; refused `BoundHarmless`; 13,908 compiled cases |
| The precise conditions that prevent it | `More.same-if`, `only-if`; `harmless`, `bound-harmless` | For all states and quotas |
| Duplicate evaluation, with a deliberately repeated call | `Client.Summed.twice` | GHC's counters, exact equality with the account |
| No worst-case conclusion | Report, sections 5 and 7 | |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA19K/{Client,Once,Right,Same,More,Controls}` | Verified core | None |
| `clients/CA19K/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings |
| `ca19k/Main`, `ca19k/Timed` | Outside both, input and output | One postulate each, `each-line` and `timed` |
| `test/refused/CA19K/*` | Refused | None |

## Decisions, and what was rejected

**A repair of CA18F's `step` stands beside it, in this step's own files.** The compiled `step` does each transition three times. Without the repair, the times would have been mostly those of the repeated work, and pausing would have looked ten times as expensive. CA18F's files were not changed, since the brief forbids it. Both versions were measured.

**The repair is an `opaque` function.** With a pragma `NOINLINE` in its place, the three copies were still there. Agda unfolds the function before GHC sees it.

**Two counters.** The control is noticed by the calls of `tick`. The repeated work inside a step is not: `tick` is right there, and only `advance` shows it.

**Time is taken inside the process, once around each reply.** A client that starts a process for each request would mostly measure the start.

**The notes on times are kept outside GHC's heap,** so that they are not part of the live data.

**`CA17B`'s search was not repaired.** It has the same three copies. So its times say what the landed search costs, and are no comparison of lists with tries. CA17D has that one.

## Left open

The same repair in CA18F and CA17B, by their owners. A limit on the time of collections. Other growths of the limit, compiled.
