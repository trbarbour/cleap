# Step CA33P: a fixed test set for the capped client, and one rule for its credit (29 December)

Source: `doc/TASK-AGDA-CA33.md`, CA33P (PR 1378). Starting commit `5a3df3da925f27308e7ec899c02aec2e32423e3e` (PR 1375), which has CA32Q (PR 1352). Report `doc/reports/REPORT-CA33P.md`. New files only, under `agda/clients/CA33P/`, `agda/test/refused/CA33P/` and `agda/ca33p/`, with their lines in `agda/caf3/inventory/CA33P.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A test set fixed before tuning | `cases.txt`, `plan.txt` | Commit `0d3ad818`, before any measurement; `cases.py` prints the same set |
| Hidden draws that need several departures | Families "two hidden", "three hidden"; `Queries.three-hidden` | Agda; `recorded.txt` |
| Computed numbers, refused cases that exhaust, many answers | Families "computed", "both-after", "chain" | `recorded.txt` |
| Zero, small and 200,000 credits against the ordinary, installed and capped clients | `CLIENTS` in `run.py` | `measured.txt` |
| Equal settled demand | Every client prints all answers and the settled status | `run.py` compares each output |
| Support, index growth, probes, fallback and first answer apart | `PARTS` in `run.py`; the counts of `insert` | `measured.txt`, `recorded.txt` |
| One predeclared rule from cheap information | `Rule.four-rounds` | Commit `8b582606`, before the held-out run |
| Outcome preservation | `Right.ask-ruled-right`, `same-reply`, for every rule | Agda; `Controls.same-replies`; `run.py` |
| Wins and regressions on held-out inputs | Report, sections 1 and 6 | `raw.csv` |
| A failed conjecture with its counterexample, and what holds | `Controls.three-away`; `Right.if-covered` | Agda |
| A smallest negative control and a passing neighbour | Two refused files, each with `neighbour` | Agda |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA33P/{Rule,Right,Queries,Controls}` | Verified core | `_*_` of `Agda.Builtin.Nat` |
| `clients/CA33P/Program` | Executable support | `Char`, `String` for requests |
| `ca33p/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA33P/*` | Refused | None |

## Decisions, and what was rejected

**The theorem is about any rule.** So the constant could be chosen by measurement, and another choice needs no new proof.

**The credit is counted in rounds, not in units.** A fixed number is generous for short keys and small for long ones. A round has the size of the question.

**The rule doesn't look at the report.** The nodes that settling will visit (CA31B's `settling`) would say what a hunt is worth, but to count them is to settle.

**A question is kept by the ordinary search's nodes and answers alone,** never by what a hunt does with it. So the set can't favour a client that hunts.

**The rule wasn't changed after the held-out run,** though that showed no gain over a fixed credit.

## Left open

A rule that uses the first report. The keys and the solver for computed numbers, which take most of the client's time there. Live memory.
