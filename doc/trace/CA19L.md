# Step CA19L: a replay hit on a real workload (25 December)

Source: `doc/TASK-AGDA-CA19.md`, CA19L, and its common acceptance. Report `doc/reports/REPORT-CA19L.md`. Starting commit `c353322`, as the brief names it. New files only, under `agda/clients/CA19L/`, `agda/test/refused/CA19L/` and `agda/ca19l/`, and the step's own lines in `agda/caf3/inventory/CA19L.tsv`. The modules import `Kics`, `Link` and landed steps only. The script uses the runner of CA10F and the memory reader of CA13B.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A landed generated query that revisits the same tree under different caller bindings | CA10F's `loose`; `Query.split-tree`, `searched-again`, `callers` | `written-out`, `how-long`, `all-fit` |
| One private completed-round record of CA18E | `Record.Kept`, `keep`; `Any`, with its limit as a part | `served-three` |
| The restored state gives the same next request as fresh execution | `serve-right`, `same-request`, `hit-right`, `miss-recorded` | `next-three`; the script, demands `1`, `2` and `r` |
| The preceding history validated, before a second round is read | `History`, `serve-both`, `serve-both-right` | `next-right`; `NextUnchecked` |
| Checking, rebasing and storage against recomputation, misses included | `Program`, engines `f`, `k`, `m`, `u`, `h` | `recorded/measured.txt`, `memory.txt`, `samples.csv`; report, section 4 |
| Bound the opportunity | `Query.left-over`; `run.py opportunity`; the misses of `triangle`, `split-triangle` | `left-of-six`, `by-limit`, `none-fits`; `recorded/opportunity.txt` |
| Change one missed key | | `changed-misses`, `changed-served`; `ChangedKey` |
| Change a failure-only read | | `asked-in-vain`, `end-differs`; `FailedQuestion` |
| Change an unrelated binding that the next round uses | | `unasked`, `next-differs`; `NextUnchecked` |
| Change the growth history | `(g == h)` in `serve-both` | `grown-differs`, `other-limit`; `OtherStep`, `OtherLimit` |
| Compare labelled replies | CA18E's `same-labels`, CA17A's `marked` | `labelled`, `labels-follow`; demand `r`; `MovedLabel` |
| Reusing an old caller's path fails a test | | `old-path`; `OldPath`; the second fault of `run.py fault` |
| Against a shared cache unless savings survive | Report, sections 1 and 7 | |
