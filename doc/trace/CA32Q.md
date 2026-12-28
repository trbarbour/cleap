# Step CA32Q: a hunt with a limit on its work, then settling from the report (28 December)

Source: `doc/TASK-AGDA-CA32.md`, CA32Q (PR 1315). Starting commit `45492774fb58b0bab947166960b14c2fdfbb2862`, which has CA31Q (PR 1306) and CA32C (PR 1320). Report `doc/reports/REPORT-CA32Q.md`. New files only, under `agda/clients/CA32Q/`, `agda/test/refused/CA32Q/` and `agda/ca32q/`, with their lines in `agda/caf3/inventory/CA32Q.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The indexed hunt in CA31Q's client | `Join.capped`; `Right.with-enough` | Agda; `run.py` |
| An explicit cap on key comparisons | `Metered`; `Credit.hunt-is`, `cost-both`, `hunt-walks-low`; `Bound.at-most-credit` | Agda; `run.py` |
| Settlement from the same report on interruption | `Join.capped-on`; `Right.with-less` | Agda; the counts in `recorded.txt` |
| Exact outcomes at zero credit and any cap | `Right.ask-capped-right`, `same-reply`, no premise | Agda; `Controls.same-replies`; `run.py` |
| A witness that departs twice from the guide | `Queries.two-hidden`; `Controls.twice-away` | Agda; "two-hidden" in `measured.txt` |
| A long losing probe | "Dependent, up to 2, no path"; two probes for "two-hidden, long" | `recorded.txt`, `measured.txt` |
| Comparisons, visits and time against immediate settlement | The column "at once" | `recorded.txt`, `measured.txt` |
| A smallest negative control and a passing neighbour | Two refused files, each with `neighbour` | Agda |
| An independent model, seven interleaved rounds | The account in `run.py` | `run.py`, `raw.csv` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA32Q/{Metered,Credit,Join,Right,Bound,Desk,Queries,Controls}` | Verified core | None |
| `clients/CA32Q/Program` | Executable support | `Char`, `String` for requests |
| `ca32q/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA32Q/*` | Refused | None |

## Decisions, and what was rejected

**One credit pays for choices, compared bits and written bits.** A cap on compared bits alone would leave the choices without a limit, because a key without bits is compared for nothing, and it would leave out half of the index's work.

**An interruption uses up the credit.** Then the hunt is one function of its cost: all of it and the rest, or nothing. Every theorem about the credit follows from that one equation.

**The client takes the hunt's reply without a proof.** `Right` compares it with CA31Q's client. A reply with a proof (CA32C's `Look`) would need a third form for an interruption, and the client only asks whether there is a path.

**The number of probes stays as a second limit,** so the client with enough credit is exactly CA31Q's.

**The credit is the user's.** The report suggests a size for these questions and sets no default.

## Left open

An index of the decided keys in settling, which now compares more keys than the hunt. Live memory.
