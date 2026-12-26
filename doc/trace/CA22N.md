# Step CA22N: the source's certificate feeds the priced product (26 December)

Source: `doc/TASK-AGDA-CA22.md`, CA22N, and its acceptance. Report `doc/reports/REPORT-CA22N.md`. Starting commit `768da081`, the first `main` with CA21N (PR 745), as the brief asks. New files only, under `agda/clients/CA22N/`, `agda/test/refused/CA22N/` and `agda/ca22n/`, and the step's own lines in `agda/caf3/inventory/CA22N.tsv`. The modules import `Kics`, `Link`, `Meaning`, `Search`, `Translated` and landed steps only. The script uses the runner of CA10F and the memory reader of CA13B.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Feed CA21N's source certificate to CA20L's product with remaining budgets | `Bridge.by-source-right` | `pairs-by-source`, `traces-by-source`; `agda/caf2/run.sh roots` |
| The bridge between the two separation predicates | `to-product`, `to-source`, `fields-separate` | the same |
| The environment evidence for open terms | `Own`, `Holds`, `Foreign-to` as premises | `open-apart`, `open-same`; `false-claim`, `two-names` |
| An ordinary fallback | `by-verdict false` | `closed-right` for `captured` and `triangle` |
| `loose`, a shared argument, a dependent draw | `Queries.Closed` | `verdicts`; `Controls`, sections 1 to 3; `DependentDraw`, `SharedArgument`, `SameOpenArgument` |
| Compare fixed-limit and remaining-limit execution | `Limits`; engines `x` and `a` in `run.py` | `limits-differ`, `fixed-same`; `FixedLimit`, `FreshLimitTrace`; `recorded/` |
| Measure the certificate's overhead | engine `v`; `run.py count` | `recorded/measured.txt`, `count.txt` |
| Actual output against an independent oracle | `account` in `run.py` | 7,930 requests, 22 with results written by hand; `recorded/fault.txt` |
| A passing neighbour for each wrong variant | `accepted` in each refused file | five refused files |
