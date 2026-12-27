# Step CA26P: a handle for the installed client (27 December)

Source: `doc/TASK-AGDA-CA26.md`, CA26P (PR 975). Starting commit `1456731cf8223e33f5154ca02dba741b2117dc49`, which has CA25C (PR 992) and #958. Report `doc/reports/REPORT-CA26P.md`. New files only, under `agda/clients/CA26P/`, `agda/test/refused/CA26P/` and `agda/ca26p/`, with their lines in `agda/caf3/inventory/CA26P.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A private handle for the approved same-key client | `Session.Handle`, `open-session`, over `CA19F.Client` | Agda |
| Agreement for every sequence of quick and final demands | `Right.same-replies` | Agda; `run.py` |
| The original quick verdict retained after settlement | `Right.quick-stays`; `Controls.final-then-quick`, `settled-twice` | Agda; `run.py` |
| Final-first memory | Live memory of `o`, `oq`, `ooq`, `oqoq`; the control `Controls.keep-apart` | `measured.txt`, `raw.csv` |
| Wrong input | `Controls.wrong-query`, `wrong-fuel`, `wrong-budget`; three refused files | Agda |
| Repeated settlement | `Right.settles-alike`; `Controls.settled-twice` | Agda; `run.py` |
| Report constructions counted in the compiled client | GHC's count of `CA22O.Use.made-with` | `recorded.txt` |
| A smallest negative control and a passing neighbour | The three refused files, each with `accepted` | Agda |
| An independent model, inner work, seven interleaved rounds | CA24P's account; GHC's counts against a prediction | `run.py` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA26P/{Session,Right,Controls}` | Verified core | None |
| `clients/CA26P/Program` | Executable support | `Char`, `String` for requests |
| `ca26p/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA26P/*` | Refused | None |

## Decisions, and what was rejected

**The statements are about `CA19F.Client`**, and use `CA19F.ClientRight`. So a change of what is installed breaks the proof here, and not only a comparison.

**CA25C's results are used, and not its handle.** That one has the indexes and the evidence in its type, and the installed client has neither.

**Two demands and not four.** The answers alone and the status alone are parts of a quick reply, and they cost the same with a handle.

**A handle that is updated by a demand was rejected.** Replies would then depend on the order, and keeping the first verdict would be a rule and not a theorem.

## Left open

Whether `CA19F` should offer a handle, and under what name.
