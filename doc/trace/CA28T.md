# Step CA28T: insertions over a line that reorders them (27 December)

Source: `doc/TASK-AGDA-CA28.md`, CA28T (PR 1037), and Tim's request of 27 December, 03:46 UTC. Starting commit `733a0b44388a09675337d61efdf6c5faa5c8f197`, which holds the two steps it depends on, CA27K (PR 1068) and CA27L (PR 1069). Report `doc/reports/REPORT-CA28T.md`. New files only, under `agda/clients/CA28T/`, `agda/test/refused/CA28T/` and `agda/ca28t/`, with their lines in `agda/caf3/inventory/CA28T.tsv`. Shared modules, earlier studies, the generator, `check.sh`, CI and the pin are unchanged. No other CA28 step is imported.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Equal-worth insertions over a line that reorders | `Accept.accept`, `heard`, `handed` | `Safe.exact`; 46,753 requests in `recorded.txt` |
| A patch indexed by its base and its result slice | `Accept.Message` | `Safe.accept-right` |
| Fuel tracked for the status | `limit` in `Message`, `below` in `Held` | `Safe.exact`, its second half; `Controls.status-alone`, `falls-back` |
| Safety for honest replies | `Safe.Honest`, `heard-right`, `exact` | Agda, for all inputs |
| The retry assumption stated | `Safe.Try.one-try`, `two-tries` | Agda; `tries` in `run.py`; `Controls.second-try` |
| Delayed middle insertions | `Controls.early-middle`, `late-middle` | `refl` |
| A duplicate end | `Controls.trimming-fails`, `repeated`; refused `TrimAndAppend` | `refl`; Agda's error |
| The same count and another status | `Controls.status-alone` | `refl` |
| A forged row | `Controls.forged-row`, `forged-others`; refused `ForgedRow` | `refl`; Agda's error; 5,000 forged scripts |
| Trimming not assumed to work | `Controls.trimming-fails` | `refl`; the fault in `recorded.txt` |
| The generated search | `Safe.rows-at`, `end-at`: CA23N's `result` | Agda |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA28T/{Accept,Safe,Controls}` | Verified core | None |
| `clients/CA28T/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca28t/Main` | Outside both, input and output | Its postulate `each-line` |
| `test/refused/CA28T/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The slice's name, and not the number of rows.** CA27L shows that both work. The name can be compared with a patch's base and result directly.

**The result is tested before the base.** So a patch whose rows are here already still tells the status, and one failed try is the most there can be.

**`misfit` patches are refused, and not repaired.** From `none` to `whole` over `ends` the middle could be cut out of the patch. That would need a second way to insert, to save one request.

**Vouching is apart from the client.** The brief asks for `Honest` to stay explicit.

**CA27L's `same-rows` was replaced by one with constant comparisons.** CA27L itself is unchanged.

## Left open

Keeping early patches. More than three slices. CA27L's slow comparison in `recognise`.
