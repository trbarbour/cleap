# Step CA25O: prepare nothing before an answer is seen (26 December)

Source: `doc/TASK-AGDA-CA25.md`, CA25O, its acceptance and the review's section "A first success may produce no answer" (PR 927). Report `doc/reports/REPORT-CA25O.md`. Starting commit `89dd143e`, a `main` with CA23R. New files only, under `agda/clients/CA25O/`, `agda/test/refused/CA25O/` and `agda/ca25o/`, and the step's own lines in `agda/caf3/inventory/CA25O.tsv`. The modules import `Kics` and landed steps only. The script uses the runner of CA10F, the memory reader of CA13B and the lists of ways of CA22N.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The review's example with two first successes | `Controls.too-early`, `not-quiet` | `AskedTooEarly`; `recorded/count.txt` |
| Instrument permission and record before the first answer | `Delay.Event`, `Client.noted`, `noted-first` | `noted-same`; the demand `v` in `run.py` |
| A private variant that delays preparation until a continuation emits | `Delay.waiting`, `Client.Delayed.delaying` | `nothing-before`; `waits`, `afterwards`; `NeverAsks` |
| The first right search fails too | `own-decisions`, `no-answer-below` | the same |
| Stream and status equality | `delaying-right`, `unknown-search`, `apart-search`, `unknown-states` | `agda/caf2/run.sh roots` |
| A cut before any answer | `cut-first`, `cut-alone` | `cut-matters`; `CutForgotten` |
| First, first two and full demand with expensive checks | `PLAN` in `run.py` | `recorded/measured.txt`, `recorded/count.txt` |
| A limit on the waiting (own addition) | `Delay.Patience` | `patience`, `patience-same`; `PatienceEnds` |
| Actual output against an independent model | `account` and `events` in `run.py` | 43,521 requests, 24 with results written by hand |
| A passing neighbour for each negative control | `accepted` in each refused file | four refused files |
