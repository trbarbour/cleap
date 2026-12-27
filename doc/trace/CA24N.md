# Step CA24N: one search of the second tree for several successes of the first (26 December)

Source: `doc/TASK-AGDA-CA24.md`, CA24N, and its acceptance (PR 866). Report `doc/reports/REPORT-CA24N.md`. Starting commit `01be3ec8`, as the brief names it. New files only, under `agda/clients/CA24N/`, `agda/test/refused/CA24N/` and `agda/ca24n/`, and the step's own lines in `agda/caf3/inventory/CA24N.tsv`. The modules import `Kics`, `Link`, `Search` and landed steps only. The script uses the runner of CA10F and the memory reader of CA13B.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Reuse across left successes with equal fuel and the same relevant decisions | `Stored` with `same-fuel` and `its-keys` | `store-search`; `Controls.shared-by-both`; engine `x` |
| The cache key condition | `Products.reuse`, `note-one`, `Stored.Valid` | `by-store-right`, `by-scope-right`; `agda/caf2/run.sh roots` |
| How full outgoing decisions are reconstructed | `select (use own a)` over `record-of` | `scope-traced`, `store-traced`; `own-ways`; `MakersWay`; demand `t` |
| Start with exact state equality | `everything` with `same-fuel` | `exact-state`; engine `X`; `recorded/hits.txt` |
| Compare with CA20L's record where separation holds | engine `o` on `loose` and `more-each-time` | `recorded/measured.txt`, `count.txt` |
| Hit and miss costs on repeated and distinct budgets | `Shapes`; engines `s`, `x`, `X`, `k`, `1` | `recorded/measured.txt`, `hits.txt` |
| Reject reuse by the answer alone, and by fuel alone | `by-answer-and-fuel`, `decisions-needed`, `fuel-needed` | `AnswerAndFuel`, `AnyFuel`; `recorded/fault.txt` |
| A small limit under a large tree stays cheap | `Reach.within`, `kept-part` | engine `w` against `s` |
| Actual output against an independent oracle | `account`, `records` in `run.py` | 17,017 requests, 26 with results written by hand |
