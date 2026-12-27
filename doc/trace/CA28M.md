# Step CA28M: one budget for all work of making records (27 December)

Source: `doc/TASK-AGDA-CA28.md`, CA28M and its acceptance (PR 1037). Report `doc/reports/REPORT-CA28M.md`. Starting commit `6e98e1c3`. New files only, under `agda/clients/CA28M/`, `agda/test/refused/CA28M/` and `agda/ca28m/`, and the step's own lines in `agda/caf3/inventory/CA28M.tsv`. The modules import `Kics` and landed steps only. The script uses the runner of CA10F, the memory reader of CA13B and the lists of ways of CA24N.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A separate budget for construction work in CA25P's scoped continuation | the purse in `Client.State` | `bounded-within`; the over-filled purse `over-budget` |
| Each visited node is charged, in empty and abandoned records too | `Work.survey`, `Work.gather-within`; the note `nothing-more` | `survey-bought`, `gather-bought`; `empty-record`, `empty-too-dear`; `EmptyIsFree`, `ThrownAwayIsFree` |
| Stop before the first unaffordable visit | a walk with an empty purse looks at nothing | `one-too-few`, `no-keys`; `OneVisitShort`; the calls in `recorded/count.txt` |
| Fall back from the unchanged starting point | `ordinarily`, with the success's own trace | `ordinary-right`; the wrong program that starts from the caller's decisions |
| Exact observations | `results` of the run | `bounded-right`, `budget-search`, `budget-decoded`, `budget-states`, without a premise |
| Total preparation of the whole invocation is bounded | one purse for the keys and all records | `bounded-within`; `few-keys` |
| An expensive empty record | trees `x` and `y` | `recorded/measured.txt`, `recorded/paid.txt` |
| Repeated failed continuations | a client that always fails | `all-three`, `only-one`, `totals`; `recorded/measured.txt`, `recorded/paid.txt` |
| CA26R's inspection and first-visible rules stay separate | neither is imported nor copied | the imports |
| Coverage, order, multiplicity, caller's decisions, fuel and status | the equations have no premise | `own-states`, `still-cut`, `decided-before`; `CutForgotten` |
| A passing neighbour for each negative control | `accepted` in each refused file | four refused files |
| An independent model, seven interleaved rounds, raw samples | `agda/ca28m/run.py` | 25,949 requests, 29 with results written by hand; `recorded/samples.csv`, `recorded/start.csv` |
