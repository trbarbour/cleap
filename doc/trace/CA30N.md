# Step CA30N: kept membership answers with a limit for entries and one for work (27 December)

Source: `doc/TASK-AGDA-CA30.md`, CA30N and its acceptance (PR 1202). Report `doc/reports/REPORT-CA30N.md`. Starting commit `087b1f36`. New files only, under `agda/clients/CA30N/`, `agda/test/refused/CA30N/` and `agda/ca30n/`, and the step's own lines in `agda/caf3/inventory/CA30N.tsv`. The modules import `Kics` and landed steps only. The script uses the accounts and runners of CA29M and CA29N.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA29N's cached membership | `Answers` in `Both.scoped`, filled by `ask-all` at the second success | `asked-true`, `ask-all-true` in `run-right` |
| CA29M's place and visit limits | `Making.make`, and two numbers through the walk | `both-kept`, `entries-bounded`, `work-bounded` |
| The same-run premise, or rebuild on mismatch | `Known-keys`, `for-name` | `carried-right`; `used-or-not`, `found-again`; engines `r` and `x` |
| Fresh replies | the pairs of the stream | `limited-right`, `limited-search`, `limited-states`, without a premise |
| Both bounds through eviction | `release`, `no-place` | `both-kept`; `one-place-short`, `no-places` |
| Through abort | `no-keys`, `no-work` | `both-kept`; `keys-too-dear`, `one-visit-short`; `WorkComesBack` |
| Through lazy demand | `first-notes` | `stopped-entries-bounded`, `stopped-work-bounded`; `stopped` |
| Mutate the second tree under an identical key | `changed`, `grown` | `old-answers`, `lost-answer`; `OtherTree`, `OtherFuel`; the wrong program without the comparison of names |
| Count membership comparisons separately | GHC's `-fhpc`, and CA29N's account | `recorded/counted.txt`; `unasked`, `asked-for-the-record` |
| Charging precedes forcing | `Making.make` | `no-node-looked-at`, `no-answer-kept`, `split-only`; `recorded/forced.txt` |
| Initial decisions, fuel, order, multiplicity and status | the equations have no premise | `decided-before`, `still-cut`, `same-pairs` |
| A passing neighbour for each negative control | `accepted` in each refused file | three refused files |
| An independent model, seven interleaved rounds, raw samples | `agda/ca30n/run.py` | 34,170 requests and 22 written by hand; `recorded/samples.csv` |
