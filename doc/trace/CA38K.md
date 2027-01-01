# Step CA38K: what should run first (1 January)

Source: `doc/TASK-AGDA-CA38.md`, CA38K (PR 1701), and Tim's request of 1 January 2027, 19:07 UTC. Starting commit `ee6f58ca95016c5ff6ebb078d4919f7ee78657e3`. Report `doc/reports/REPORT-CA38K.md`. New files only, under `agda/clients/CA38K/`, `agda/test/refused/CA38K/` and `agda/ca38k/`, with their lines in `agda/caf3/inventory/CA38K.tsv`. CA35S, CA36R, CA37G and CA37R, shared modules, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Direct counting at once, short prefixes and then regional work, ordinary alone, CA37R | `First.Policy`, `Run.run` | `known.txt`, `fresh.txt`, `times.txt` |
| The original 3,000, and the 1,114 apart | `known` in `run.py` | `known.txt` |
| A new unfiltered sample with low overlap, containment, repeated images, large hidden chains and many separate regions | `fresh` in `run.py`, 2,100 families in seven classes | `fresh.txt` |
| Account for singles, repeated work, all budgets and setup | One credit for whoever asks; `counted` in `run.py`; whole processes are timed | `Spent.within`; `known.txt`, `work.txt`, `times.txt` |
| Equal total credit, and time to the exact answer | `limits-at`, `spent` | `Right.safe`, `ends`; `times.txt` |
| Timeouts stay as censored results | `measured` in `run.py` | `times.txt` |
| The policy is pinned before the fresh evaluation | `PINNED` and the seeds | Commit `566750f0`, pushed before the fresh sample was first run |
| Say whether a named option is justified | `chosen` | `Right.chosen-ends`, `Bound.no-dearer`; the report, section 1 |
| No other CA38 improvement is assumed | Landed modules only | The imports |
| Smallest negative control with a passing neighbour | `TooEarly`, `PaidOnce`, `UnseenSides` | Agda refuses them |
| Slow closed proofs in a leaf module | `Controls` | A changed number in a copy is refused |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA38K/{First,Bound,Spent,Right,Controls}` | Verified core | None |
| `clients/CA38K/Program` | Executable support | Characters and strings for requests, imported |
| `ca38k/Main` | Driver, outside both | Its postulate for input and output |
| `test/refused/CA38K/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**One credit for a whole count.** CA37R has three budgets, and CA35S one for its client and one for its probes. Here each part gets what the part before has left, so that policies can be compared at the same credit. Rejected: to compare budgets part by part, since then a policy that moves work from one part to another looks cheaper than it is.

**The option decides from the hints alone.** They come from positions, without a solve. Rejected: to run the client first and then decide by its ledger. Its pairs and triples are solved again by direct counting, and the sample of before shows what that costs.

**No amount of credit is named for `ordinary` and `joined`.** Their limits can stay apart whatever they are given, for `ordinary`, and for `joined` the amount depends on what the sum finds. `Right.Enough` says so by being empty for them.

**The proofs use the client's kept limits and the verdict's own theorem** instead of comparing two instances of the client. This took the check of `Right` from four minutes to eight seconds.

## Left open

Whether the option is offered by name is Tim's.
