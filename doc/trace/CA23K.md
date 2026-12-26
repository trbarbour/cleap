# Step CA23K: a budget for the test of independence (26 December)

Source: `doc/TASK-AGDA-CA23.md`, CA23K, and its acceptance (PR 813). Report `doc/reports/REPORT-CA23K.md`. Starting commit `ebae4568`, as the brief names it. New files only, under `agda/clients/CA23K/`, `agda/test/refused/CA23K/` and `agda/ca23k/`, and the step's own lines in `agda/caf3/inventory/CA23K.tsv`. The modules import `Kics`, `Link`, `Meaning` and landed steps only. The script uses the runner of CA10F and the memory reader of CA13B.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A budget of the inspection, independent of search fuel | `Inspect.inspect`, with looks and comparisons | `fuel-is-no-budget`; `FuelIsEnough` |
| A successful verdict supplies separation | `Inspect.apart-means`, `Bounded.apart-separate` | `agda/caf2/run.sh roots` |
| Running out falls back to ordinary evaluation | `Bounded.Run.bounded` | `late-right`; `SpentIsApart`; `recorded/fault.txt` |
| Ordered outcome and trace equality on both routes | `bounded-search`, `bounded-traced` | the same; `both-traced`, `both-cut` |
| Count every inspection, and comparisons separately | the two numbers in a `Finding`; `apart-means`, `enough` | `exact-budgets`, `too-little`; `EndsAreFree`, `ComparesForgotten`; `recorded/count.txt` |
| Don't force the uninspected tree in the fallback | `only-shown`, `shown-small` | `wide-left`; `SecondTreeFirst`; `recorded/count.txt` |
| Deep disjoint trees | `Shapes.line` | `exact-budgets`; `recorded/measured.txt` |
| A first shared key near the end | `Shapes.late` | `late-key`, `not-yet-seen`, `late-wrong` |
| A zero budget | `nothing-allowed`, `late-right` | `ZeroBudget` |
| A very small requested prefix | `Bounded.first-pairs`, `first-right` | `wide-first`; `recorded/measured.txt` |
| Compare source evidence of CA21N | `Bounded.Run.informed`, `Source` | `verdicts`, `loose-right`, `loose-traced`; `recorded/measured.txt` |
| A very wide reachable tree | `Shapes.wide` | `wide-unread`, `wide-cut`; `recorded/measured.txt` |
| Actual output against an independent oracle | `account` and `finding` in `run.py` | 14,735 requests, 22 with results written by hand |
| A passing neighbour for each wrong variant | `accepted` in each refused file | six refused files |
