# Step CA36P: large amounts after answers that are taken first (30 December)

Source: `doc/TASK-AGDA-CA36.md`, CA36P (PR 1571). Starting commit `001d878051e87f7514eb0b44309bd2989dde4260` (PR 1569). Report `doc/reports/REPORT-CA36P.md`. New files only, under `agda/clients/CA36P/`, `agda/test/refused/CA36P/` and `agda/ca36p/`, with their lines in `agda/caf3/inventory/CA36P.tsv`. `CA19F.GivenAmount`, the installed client and all shared files are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A private caller for CA35A's settled dependent bundle | `Caller.settle`, `first`, `hunt` | `Right.bundle-right`, `first-rows`, `first-right` |
| CA35P's numeral argument wherever its proof applies | `Caller.route-of`; `ask-after`, `quick-after` with `gathered-but` | `Right.route-same`, `list-after` |
| Which key lists must be identical for earlier decisions | Report, section 3 | `Right.list-if`, `list-after`, `any-list`; `Controls.old-list`; `OldList` is refused |
| Computed fallback preserved | `computed` in each function | `Right.settle-same`, `after-same`; `Controls.either` |
| Agreement at every fuel and path | Fuel, budget, path and decisions are arguments of the theorems | `Right.settle-right`, `hunt-right`, `after-right`, `both-ways` |
| A wrong numeral | `Amount` asks for its proof | `WrongNumber` is refused; `Controls.wrong-number` shows what it would do |
| A target containing a choice | It has no number | `OpenAmount` is refused; `Controls.either`; 45 amounts in `recorded.txt` |
| A cut | | `Controls.too-much-cut`; 5,668 requests in `recorded.txt` |
| 10^9 with small draws | | `Controls.too-much`; `recorded.txt`, `times.txt` |
| Generated traversals against GivenAmount on the common domain | `run.py`, `grown` | `recorded.txt`; `Right.as-given`, `quick-as-given` |
| Slow runs capped, timeouts reported | 10 s and 2 GB for each timed run | `times.txt`: three were stopped |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA36P/{Caller,Right,Controls}` | Verified core | None |
| `clients/CA36P/Program` | Executable support | `Char`, `String` for requests |
| `ca36p/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA36P/*` | Refused | None |

## Decisions, and what was rejected

**The clients that settle need no list without the amount.** Their keys are those of the sum, which never has the amount. Only the route read it. So CA34P's route is enough there.

**GivenAmount after decisions is a second function and not a replacement.** It shows where the list does matter, and it is the direct comparison with what is installed.

**The list is gathered after the decisions.** The list from before would give the same outcome, but it says less at once.

**An open amount stays with the computed way, also if a decision settles it.** `list-if` shows that its keys could be left out then. The route would have to be read again after the decisions, which no landed client does.

## Left open

Nothing for this step. Whether `CA19F.GivenAmount` should take answers is a change for users, and Tim's decision.
