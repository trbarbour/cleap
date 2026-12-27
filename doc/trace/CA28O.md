# Step CA28O: an unknown status is "cut", with a certificate (27 December)

Source: `doc/TASK-AGDA-CA28.md`, CA28O and its acceptance (PR 1037). Report `doc/reports/REPORT-CA28O.md`. Starting commit `0e52264b333c6792dc9b4274f193e8565a3c24c0`, which contains CA27B and CA27C. New files only, under `agda/clients/CA28O/`, `agda/test/refused/CA28O/` and `agda/ca28o/`, and the step's own lines in `agda/caf3/inventory/CA28O.tsv`. The modules import `Kics` and landed steps only.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The chain-specific sum-evidence verdict | `Use.one-search`, `told`; `Chains.ask-chain` | Agda; `run.py` |
| Unknown becomes cut only under the route certificate | `Use.ask-certified` takes CA27B's `Through-route`; `ask-tried` tests a path | the types; refused `Unfounded`; two wrong programs |
| Exact ordinary status and answers for every budget | `Right.ask-right`, `ChainsRight.chain-right` | Agda; `run.py` with budgets 0, 1, 2 and 20 |
| Refuse an unsupported dependent bound | `Controls.unfounded`, `no-way`; refused `Dependent` | Agda |
| Refuse a preset that blocks the required path | `Controls.blocked`, `no-way-before`; refused `Blocked` | Agda |
| Compare work with settlement and zero budget | Report, section 6; `Right.visits-less` | GHC's counters against the account; `recorded/raw.csv` |
| Caller's decisions, fuel, order, multiplicity and status | `Right.after-right`, for whole outcomes | Agda; every choice of decisions for 34 small queries |
| A passing neighbour for each negative control | `branching-less`, `went-on`; `accepted` in each refused file | Agda |
| Connected to landed definitions | CA20F's judgement, CA23Q's search, CA27B's certificate, CA27C's order of reports | `Right.found-verdict` |
| An independent model | CA18B's account, and following the path in the numbers | `run.py` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA28O/{Preset,Way,Use,PresetRight,Right,Chains,ChainsRight,Controls}` | Verified core | None |
| `clients/CA28O/Program` | Executable support | `Char`, `String` for requests |
| `ca28o/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA28O/*` | Refused | None |

## Decisions, and what was rejected

**The certificate is an argument, not a flag.** A user can't ask for the conversion without it. A runtime test alone would have done, but then a chain would pay for a question whose answer Agda knows.

**Decisions are taken into the numbers, and the search begins again with none.** The other design prices the old keys under the decisions. It has to refuse chains whose draw was decided for a value, and it needs CA20F's and CA22L's proofs once more for a search that begins with decisions.

**The definitions are apart from the theorems**, so that wrong programs can be built from copies.

**CA19F's own client isn't changed.** Its type has no place for a certificate, and adoption is Tim's decision.

## Left open

A condition that allows a repeated key on the other side (`weighed`). A cheap price for dependent draws.
