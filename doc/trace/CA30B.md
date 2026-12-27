# Step CA30B: is CA29S's witness necessary? (27 December)

Source: `doc/TASK-AGDA-CA30.md`, CA30B (PR 1202). Starting commit `087b1f369ed54d39dcb70968ec6951830119a4de`, which has CA29S (PR 1196). Report `doc/reports/REPORT-CA30B.md`. New files only, under `agda/clients/CA30B/`, `agda/test/refused/CA30B/` and `agda/ca30b/`, with their lines in `agda/caf3/inventory/CA30B.tsv`. No earlier study, shared module, generator, `check.sh`, CI or pin is changed.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Separate keys first demanded behind the guard from keys met in it | `Behind.Passes`, `asks-split`, `passes-asks`, `Only-behind` | Agda; `run.py` |
| Under the premises of `guard-path`, a witness or a checked counterexample for a reachable point | `Controls.premises`, `no-way`, for a generated query; `Behind.resolved` | Agda; `run.py` |
| The guard-only restriction | `Guard.alone-witness`, `witness-alone`, `some-witness?` | Agda; `run.py` |
| A key used only by the answer | `Controls.not-covered`, `no-way-spare`; `test/refused/CA30B/Uncovered` | Agda; `run.py` |
| A repeated key on incompatible branches | The key of `x` in `both-after`; `Controls.no-way`, `no-way-after` | Agda; `run.py` |
| What it means for the client | `Seen.unknown-witness` | Agda; `run.py` |
| A smallest negative control and a passing neighbour | Two refused files, each with `neighbour` | Agda |
| An independent model, inner work, seven interleaved rounds | Every path tried in Python; GHC's counts | `recorded.txt`, `measured.txt`, `raw.csv` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA30B/{Behind,Seen,Guard,Queries,Controls}` | Verified core | None |
| `clients/CA30B/Program` | Executable support | `Char`, `String` for requests |
| `ca30b/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA30B/*` | Refused | None |

## Decisions, and what was rejected

**The witness isn't widened to keys behind the guard.** `Full` would be exact, but the client never needs it (`Seen`), and it depends on the target.

**The guard alone is the landed tree with the answer replaced by one value,** so the landed theorems about trees apply to it.

**The theorem about the client compares with a tree that has one path only.** So CA27B's `paid` does the accounts, and only the solver's steps are new.

## Left open

The converse for the client when the answer has keys that the evidence doesn't.
