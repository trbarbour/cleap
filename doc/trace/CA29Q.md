# Step CA29Q: the typed chain client beside both installed clients (27 December)

Source: `doc/TASK-AGDA-CA29.md`, CA29Q and its acceptance (PR 1148). Report `doc/reports/REPORT-CA29Q.md`. Starting commit `49c4b2cd`, which holds CA28O. New files only, under `agda/clients/CA29Q/`, `agda/test/refused/CA29Q/` and `agda/ca29q/`, and the step's own lines in `agda/caf3/inventory/CA29Q.tsv`. The modules import `Kics` and landed steps only. The script uses the runner and the queries of CA28O and the memory reader of CA13B.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Compare the typed chain client with `CA19F.Client` and `CA19F.Improved` | `Compare` | `as-client`, `as-improved`; `four-clients`; `recorded/check.txt`, `recorded/measured.txt` |
| Nonempty initial decisions, where the reference is the ordinary search | `ask-after`, `ask-chain-after` | `outcome-after`, `as-proposal-after`; `decided-for-a-value`, `decided-to-go-on`; 138,146 requests |
| Certified, tried, rejected and ordinary routes apart | `Way`, `way-of` | `chain-way`; `below-the-price`, `refused-path`, `no-package`, `open-target`; `RefusedIsCut` |
| Order | equations of whole outcomes | `outcome-right`; `OrderForgotten` |
| Status | `refined`, `settled-by` | `told-right`, `chain-known`, `keeps-improved`, `keeps-client`; `InstalledTells` |
| Package failure | the route `plain` | `no-package`, `open-target`; queries `a` and `x` |
| Compiled proof erasure | the certificate is an argument that isn't used | `run.py erased`; the last count in `recorded/check.txt` is 0 |
| Cost of copying presets under repeated decisions | sessions `r` and `s` | `step-right`; `OtherSide`; counts and times of the sessions |
| A minimal named API, not installed | `Proposal` | `ProposalRight`; section 7 of the report |
| A passing neighbour for each negative control | `accepted` in each refused file | four refused files |
| An independent model, seven interleaved rounds, raw samples | `agda/ca29q/run.py` | 251,540 requests; `recorded/raw.csv` |
