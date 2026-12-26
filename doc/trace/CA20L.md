# Step CA20L: the pairs of two independent draws from one record (26 December)

Source: `doc/TASK-AGDA-CA20.md`, CA20L, and its common acceptance. Report `doc/reports/REPORT-CA20L.md`. Starting commit `790d90c`, as the brief names it. New files only, under `agda/clients/CA20L/`, `agda/test/refused/CA20L/` and `agda/ca20l/`, and the step's own lines in `agda/caf3/inventory/CA20L.tsv`. The modules import `Kics`, `Link` and landed steps only. The script uses the runner of CA10F and the memory reader of CA13B.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| CA19L's generated `loose` family | `Loose.loose-pairs`, on CA19L's `first-number` and `second-number` | `loose-right`, for every bound |
| The second number's answers and prices computed once | `Priced.gather`, `Product.product` | `Controls.prices`; `recorded/count.txt`, 3,781 steps for 60 |
| Select by each caller's actual remaining budget | `Priced.select` | `select-right`, `select-search`; `own-fuel`; `WholeLimit` |
| Branch order and multiplicity | `Product.pairs-right` | `all-pairs`; `OtherOrder`, `OncePerValue` |
| The cut, with failed paths | `Priced.greatest` | `failed-cut`, `failures-count`; `FailedWay`; the first fault of `run.py fault` |
| Spare fuel, if the observer sees it | `Product.pair-traces`, `product-right` | `traces-right`, `loose-traces`; `spares`; `RecordSpare`; demand `t` |
| Against fresh searches and CA19L's checked first record | `Program`, engines `f`, `k`, `p` | `recorded/measured.txt`, `samples.csv` |
| No shared cache | the record is local to `product` | by reading |
| p = 60 at limits 120 and 180, a low limit | `run.py`, `PLAN` | `recorded/measured.txt` |
| Extra decisions of the caller | `pairs-right` for all decisions | `decided-before`; `OtherDecision`; `before` 1, 2 and 3 |
| A dependent triangle that is excluded | `Product.separate`, `checked` | `checked-right`; `triangle-excluded`, `triangle-wrong`, `keys-matter`; `DependentTriangle`; the third fault |
| Precomputation and retained rows charged | every time includes the record | `recorded/measured.txt`, `memory.txt` |
| Break-even under the client's own schedule | query `w` | report, section 4 |
