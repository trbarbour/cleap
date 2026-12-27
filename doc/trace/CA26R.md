# Step CA26R: an allowance and scoped records in the continuation client (27 December)

Source: `doc/TASK-AGDA-CA26.md`, CA26R and its acceptance (PR 975). Report `doc/reports/REPORT-CA26R.md`. Starting commit `9bae6434`, a `main` with CA25N, CA25O and CA25P (PRs 952, 971, 972). New files only, under `agda/clients/CA26R/`, `agda/test/refused/CA26R/` and `agda/ca26r/`, and the step's own lines in `agda/caf3/inventory/CA26R.tsv`. The modules import `Kics` and landed steps only. The script uses the runner of CA10F, the memory reader of CA13B and the lists of ways of CA24N and CA25N.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| One global allowance for all inspections, and a limit for each | the purse that goes through `Client.calls`; CA25N's `Rule` | `calls-paid`, `calls-within`; `runs-out`, `five-each`, `too-much`; `AllowanceAgain` |
| Scoped records in the client | `Client.scoped-way`, CA25P's `with-records` | `Call.ways-mean`, `calls-right` |
| What happens when the allowance ends first | `Unknown`: `scoped` or `plain` | `calls-right` for both; `runs-out`, `stopped`, `nothing-left` |
| Unlimited waiting, a finite threshold, plain streaming | `Patience`; engines `w`, `2`, `0`, `a`, `g` of `Program` | `recorded/measured.txt` |
| The first-visible guarantee only where it is justified | `Waits.Calm`; `calls-calm` with its premise `AllPatient` | `not-every-patience`, `two-are-enough`; `CalmTooEarly` |
| Coverage, order, multiplicity, caller's decisions, fuel and status | the equations have no premise | `calls-right`, `calls-search`, `calls-states`; `decided-before`, `cuts-stay`; `CutForgotten` |
| Skipped preparation | `Waits.after` inspects only if a success is left | `waits`, `none`, `saved`; `InspectedForNothing`; `recorded/saved.txt` |
| Record size | request `z`, the account's entries | `recorded/saved.txt`, `recorded/memory.txt`, `recorded/count.txt` |
| Failed continuations | clients that go on from few pairs, or none | `recorded/measured.txt`, `recorded/saved.txt` |
| A passing neighbour for each negative control | `accepted` in each refused file | four refused files |
| An independent model, seven interleaved rounds, raw samples | `agda/ca26r/run.py` | 58,099 requests, 31 with results written by hand; `recorded/samples.csv` |
