# Step CA29O: checking a deliberately shortened page (27 December)

Source: `doc/TASK-AGDA-CA29.md`, CA29O (PR 1148), and Tim's request of 27 December, 14:19 UTC. Starting commit `b19ded70933e805712f383c5b68402905aaaf960`. Report `doc/reports/REPORT-CA29O.md`. New files only, under `agda/clients/CA29O/`, `agda/test/refused/CA29O/` and `agda/ca29o/`, with their lines in `agda/caf3/inventory/CA29O.tsv`. Shared modules, earlier studies, the generator, `check.sh`, CI and the pin are unchanged. No other CA29 step is imported.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A page at an absolute start with a maximum length | `Page.Question`, `Page.verdict` | Agda |
| Next rank, more rows and status told apart | Three fields of `Page.page`; `more-and-cut`, `more-and-ended`, `none-and-cut`, `none-and-ended` | `refl`; refused `CutMeansMore` |
| Exact agreement with slicing the reference | `Right.accepted-page`, `page-accepted`, with `Page.cut-out` | Agda, for all questions; 234,850 requests in `recorded.txt` |
| A full page, or absence at the next rank | The sixth test of `verdict` | `Controls.one-short`; refused `ShortPage` |
| Zero length, missing middle, duplicate, overshoot, a cut with no further affordable rows | `no-length`, `missing-middle`, `twice`, `one-too-many` and `behind-end`, `none-and-cut` | `refl` |
| Query labels compared before accepting | The first test of `verdict` | `Controls.elsewhere`; `accepted-page` gives the label back |
| Performance studies: work counted, seven rounds, raw samples | `Work.checks-most`; `run.py` | Agda; `recorded.txt`, `table.txt`, `raw.csv`, `memory.txt` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA29O/{Page,Right,Work,Controls}` | Verified core | None |
| `clients/CA29O/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings, imported |
| `ca29o/Main` | Outside both, input and output | Its postulate `each-line` |
| `test/refused/CA29O/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**A named refusal, and not a Boolean.** A client can tell a mixed-up reply from a wrong one. The two theorems are about `nothing`, so they are as strong.

**The page says itself whether more rows follow, and the check compares that.** The client could work it out alone, but then a wrong statement by the sender would go unnoticed.

**The length before the rows.** The other order gives the same pages, but its work grows with what is sent.

**The builtin `_==_` for numbers.** A comparison by recursion on numbers counts down when compiled.

## Left open

Pages under growing fuel. A sender that makes such pages from a saved search.
