# Step CA30A: the certified chain client by name (27 December)

Source: `doc/TASK-AGDA-CA30.md`, CA30A and its acceptance (PR 1202). Report `doc/reports/REPORT-CA30A.md`. Starting commit `087b1f36`. New files under `agda/clients/CA30A/`, `agda/test/refused/CA30A/` and `agda/ca30a/`, with `agda/caf3/inventory/CA30A.tsv`. Outside them only what the brief lists: the module `agda/clients/CA19F/Certified.agda`, its line in `agda/ca19f/roots.txt`, its line in `agda/caf3/inventory/CA19F.tsv`, and a section in `doc/trace/CA19F.md`.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A small `CA19F.Certified` | four imports, no definitions | the module |
| Reuse `Chains` and `ChainsRight`, copy no solver | re-exports of CA28O | the module's imports |
| CA29Q isn't imported into the façade | | the audited closure of `ca19f/roots.txt` |
| Only what a caller needs | the table of the report, section 1 | `Caller` uses nothing else for the client and the evidence |
| `Drawn-all` and `Chain-offer` explicit | arguments of both calls | their types |
| A checked standalone caller from a generated offer | `CA30A.Caller` | `ask-stamps`, `ask-stamps-after` and their laws |
| Where each proof comes from | comments in `Caller`; report, section 2 | |
| Agreement with Client and Improved on the original inputs | `Agree` | `as-client`, `as-improved` |
| Agreement with the ordinary search under decisions | `chain-after-right` | `ask-stamps-after-right`; 26,109 compiled requests |
| Zero fuel, cutoff, exhaustion | `Controls` | `zero-fuel`, `one-too-few`, `some-and-cut`, `unpayable` |
| Repeated answers | the query shows a sum of two draws | `twice-the-same` |
| A preset key | | `preset`, `preset-cut`, `passed-over`, `entries` |
| An unsupported dependent chain is refused | refused `Dependent` | expected `UnequalTerms` at the second draw |
| Its ordinary answer apart | `Controls` | `ordinary-answer` |
| No path test, defaults, generator or guide edits | | the list of changed files |
| Closure without cycles, both sets of roots audited | report, section 5 | `caf2/run.sh roots` for both |
| An independent model | `agda/ca30a/run.py` | 69,066 requests; four wrong clients |

## Audit classes

| Path | Class |
| --- | --- |
| `clients/CA19F/Certified`, `clients/CA30A/{Caller,Agree,Controls}` | Verified core |
| `clients/CA30A/Program` | Executable support |
| `ca30a/Main` | Driver, with the one postulate for input and output |
| `test/refused/CA30A/*` | Refused |

## Decisions, and what was rejected

**Laws and client in one module.** Two modules, as for `Client`, would let a program load less. But the evidence's types come with proofs already, and a caller who writes evidence wants the law.

**The agreement stays in CA30A.** In the façade it would bring both other clients into each caller.

**A new query for the caller.** CA28O's `ask-change` and `ask-wider` are such callers already, but they are inside the module that a caller should be able to do without.
