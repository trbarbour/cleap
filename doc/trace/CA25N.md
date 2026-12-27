# Step CA25N: one allowance for a sequence of tree checks (26 December)

Source: `doc/TASK-AGDA-CA25.md`, CA25N, and its acceptance (PR 927). Report `doc/reports/REPORT-CA25N.md`. Starting commit `a5558f9c`, as the brief names it. New files only, under `agda/clients/CA25N/`, `agda/test/refused/CA25N/` and `agda/ca25n/`, and the step's own lines in `agda/caf3/inventory/CA25N.tsv`. The modules import `Kics` and landed steps only, and nothing of CA23R. The script uses the runner of CA10F, the memory reader of CA13B and the lists of ways of CA23K.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Landed CA23K on successive independent pairs | `Series.test`, `Series.Answers.ask`, `series` | `agda/caf2/run.sh roots` |
| Carry the remaining looks and comparisons | `Purse.unused`, `Series.goes-on` | `mixed-bills`, `one-look-short`; `FailureIsFree` |
| Ordinary search on exhaustion | `nothing-left`, `ask-right` | `used-up`, `same-answers`; `ReadsWithoutComparisons`; `recorded/count.txt` |
| Cumulative conservation | `used-and-left`, `one-kept`, `all-kept`, `all-within` | `mixed-bills`; the demand `u` in `run.py` |
| Equality of traces | `series-traced`, `series-search` | the same; the demand `t` in `run.py` |
| Every test fails late | `Shapes.wide-late`, CA23K's `late` | `dear-bills`; `recorded/measured.txt`, `recorded/count.txt` |
| The first cheap success exhausts one budget | `used-up` | `recorded/measured.txt`, `recorded/count.txt` |
| A control that restores the comparisons but keeps the looks | `Restored.comparisons-again` | `given-back-bills`, `comparisons-not-kept`, `no-answer-shows-it`; `ComparisonsBack`; `recorded/fault.txt` |
| A limit for one test, taken from the same allowance (own addition) | `Series.at-most`, `one-within` | `with-limit`, `no-gift`; `LimitIsAGift` |
| Actual output against an independent model | `answers`, `tested` and `calls` in `run.py` | 10,828 requests, 28 with results written by hand |
| A passing neighbour for each negative control | `accepted` in each refused file | four refused files |
| Count inner work, live memory, startup, raw samples | `count`, `memory`, `measure` in `run.py` | `recorded/` |
