# Step CA27N: a record serves again after another history (27 December)

Source: `doc/TASK-AGDA-CA27.md`, CA27N and its acceptance (PR 1016). Report `doc/reports/REPORT-CA27N.md`. Starting commit `d4b040b4`. New files only, under `agda/clients/CA27N/`, `agda/test/refused/CA27N/` and `agda/ca27n/`, and the step's own lines in `agda/caf3/inventory/CA27N.tsv`. The modules import `Kics` and landed steps only. The script uses the runner of CA10F, the memory reader of CA13B and the lists of ways of CA24N.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Reuse across histories with identical restrictions to the names read | `Again.look`, `by-reading`, `by-all`, `by-list` | `as-read-enough`, `agrees-always`, `either-order`; `by-what-is-read` |
| A sufficient key including fuel | `Key.enough`, `Entry.limit` | `found`; `more-left`, `less-left` |
| Unrelated decisions reattached; order, multiplicity and status kept | `at-answer` serves with the success's own decisions | `again-search`, `again-traced`; `the-other-order`; 64,178 requests, 28 with results written by hand |
| Permuted histories as a positive test | `both-orders`, `Shapes.in-turn` | `by-sorted-list` against `by-lists`; `recorded/measured.txt` |
| One read bit left out | `passes-on (k₁ ∷ [])` | `a-wrong-pair`; `NameLeftOut`; a wrong program in `run.py` |
| Fuel left out | `served-from 1 2` | `a-short-record`; `FuelLeftOut`; a wrong program in `run.py` |
| Key construction against saved work, on useful and single-use records | `in-turn`, `captured`, `triangle` in `PLAN` | `recorded/measured.txt`, `recorded/count.txt` |
| Within a single invocation | the store begins empty in `pairs-with` | |
| A passing neighbour for each negative control | `accepted` in each refused file | four refused files |
