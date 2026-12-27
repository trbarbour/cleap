# Step CA27R: choose between the ordinary and the limited product before any record is made (27 December)

Source: `doc/TASK-AGDA-CA27.md`, CA27R and its acceptance (PR 1016). Report `doc/reports/REPORT-CA27R.md`. Starting commit `7d2ed620`, a `main` with CA26M and CA26N (PRs 1038, 1011). New files only, under `agda/clients/CA27R/`, `agda/test/refused/CA27R/` and `agda/ca27r/`, and the step's own lines in `agda/caf3/inventory/CA27R.tsv`. The modules import `Kics` and landed steps only. The script uses the runner of CA10F, the memory reader of CA13B and the lists of ways of CA24N and CA26M.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Choose before a record is made from source evidence | `Choice.Chosen.choice-made`, a function of the term and the caller's word only | its type; `choices`; `LateIsLimited`; `recorded/count.txt` |
| Semantics for every forecast and allowance | `pairs`, `with-states`, `in-turn` for every `Policy` | `chosen-search`, `chosen-traced`, `chosen-decoded`, without a premise; `same-answers` |
| Preparation before the first output | request `1`, the first answer of the stream | `recorded/measured.txt`, `recorded/count.txt` |
| Overflow | an allowance one entry too small, and none | `one-too-few`, `nothing-allowed`; `AbandonedIsFree`; `recorded/measured.txt` |
| Reuse on shared-first and shared-last terms | `captured`, `early`, `late`; the bound `entries-foreseen` | `without-forecast`; `LateIsBounded`; the account in `run.py` |
| A correct forecast with zero reuse | `Programs.barren` | `barren-foreseen`, `barren-no-reuse`; `barren-pays`; `BarrenReuses` |
| CA26R's continuation policy out of scope | no continuation is imported | the imports |
| Coverage, order, multiplicity, caller's decisions, fuel and status | the equations have no premise | `chosen-traced`; 39,224 compiled requests |
| A passing neighbour for each negative control | `accepted` in each refused file | four refused files |
| An independent model, seven interleaved rounds, raw samples | `agda/ca27r/run.py` | 40 results written by hand; `recorded/samples.csv` |
