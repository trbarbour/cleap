# Step CA28N: a bound on the work before a first answer (27 December)

Source: `doc/TASK-AGDA-CA28.md`, CA28N and its acceptance (PR 1037). Report `doc/reports/REPORT-CA28N.md`. Starting commit `6e98e1c3`. New files only, under `agda/clients/CA28N/`, `agda/test/refused/CA28N/` and `agda/ca28n/`, and the step's own lines in `agda/caf3/inventory/CA28N.tsv`. The modules import `Kics` and landed steps only. The script uses the runner of CA10F, the memory reader of CA13B and the lists of ways of CA24N.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Derived from CA25O | `Client.Measured`, the landed client with its visits | `delaying-same`, `unknown-same`; the calls in `recorded/count.txt` |
| A restricted class of continuations | `First.Small`, tests as members | `small-modest`, `testing-small`; `NotSmall` |
| A constructive bound for each rejected pair | `Bound.Modest`, `w` and `a` | `asked-bounded`; `RefusedIsFree`, `without-refused`, `without-answer` |
| A bound on how many can precede success | `Bound.Few`, on the pairs of the landed search | `pairs-are`, `few-count`, `few-rejected`; `TooFewRefused` |
| Upstream search work is explicit | `Later.upstream` | `upstream-bound`, `sized-bound`; `SearchIsFree`, `without-search`, `one-pair-less` |
| Why a prefix without preparation can't bound latency | `Latency` | `quiet-not-quick`, `late-search`, `late-client`, `late-count` |
| No successes, immediate success, a long failing prefix | `none`, `no-pair-at-all`; `at-once`; `behind-forty` | the same in `recorded/measured.txt` and `recorded/work.txt` |
| No scoped-product policy is changed | none is imported | the imports |
| Coverage, order, multiplicity, caller's decisions, fuel and status | `search-measured` has no premise | `no-fuel`, `client-cut`; the check |
| A passing neighbour for each negative control | `accepted` in each refused file | four refused files |
| An independent model, seven interleaved rounds, raw samples | `agda/ca28n/run.py` | 51,860 requests, 29 with results written by hand; `recorded/samples.csv` |
