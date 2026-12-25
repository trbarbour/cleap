# Step CA19H: settle payment status without a second walk (25 December)

Source: `doc/TASK-AGDA-CA19.md`, CA19H (PR 653). Starting commit `c353322ba229bb862f5ac0eda121e833d5f614bd`. Report `doc/reports/REPORT-CA19H.md`. New files only, under `agda/clients/CA19H/`, `agda/test/refused/CA19H/` and `agda/ca19h/`, with their lines in `agda/caf3/inventory/CA19H.tsv`. The runtime, the generator, CA11H, CA13D, CA15E, CA18B, shared modules, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A direct status test from the two bounds and the fuel | `Rule.rule` | `Right.rule-right` |
| Start from CA11H's results | CA13D's `change-ends`, which comes from CA11H's `closed` | `rule-right` |
| Which equality connects their tree to `Payment.same-result` | `Payment.tree-seen`; both sides end at `result tied` | `direct-right`, `as-settled` |
| Full outcome equality with the reference | `Direct.direct` | `direct-right`, for all inputs, budgets and fuels |
| No forced reference walk in the compiled client | `rule` takes no tree | `run.py`: 0 calls of `Kics.Runtime.search` |
| Expose a freshness or shape hypothesis | None for this query; the shape in general | `Shape.after-both`, `zero-decides` |
| Zero bounds | `Controls.no-coins`, `one-bound` | By `refl` |
| Just below the boundary and at it | `boundary`, `recorded-boundary` | By `refl`, and by `direct-right` |
| No model | `no-model` | By `refl` |
| The recorded 241, 120, 60, 90 | `recorded`, `recorded-reference` | By `refl`, and by `direct-right`; counted in `recorded.txt` |
| A deliberately retraversing version is detected | `Direct.walking` | `run.py`: as many calls as the reference |
| Compiled demand apart from definitional equality | `walking-same`, `not-told-apart` | GHC's counters, against CA18B's account |
| An early-failure tree outside the fragment | `Early.early`, generated | `early-ends`, `no-rule-for-early`; refused `EarlyFailure` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA19H/{Rule,Direct,Right,Shape,Early,Controls}` | Verified core | None |
| `clients/CA19H/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings |
| `ca19h/Main` | Outside both, input and output | Its postulate `interact` |
| `test/refused/CA19H/*` | Refused | None |

## Decisions, and what was rejected

**The existing status rule is used, and not proved again.** The planning thread's probe had shown that CA13D's and CA18B's theorems meet at the same search.

**The rule stands in a module of its own, with numbers only in its type.** So a later change can't bring a tree into it unnoticed.

**GHC's counters, and not a marked copy of the search.** A copy would be another program. The counters see the landed modules as they are.

**The control has the same value as the direct version.** A control that differs in its result would be caught by comparing results, and would say nothing about the counts.

**`early` is a generated query and not a tree written by hand.** It pays the same payments in the same order, so only the place of the test differs.

**The repeated pruned search was not repaired.** `visit` belongs to CA15E. The report names it.

## Left open

A status rule for the query with the fee, and a formula for `early`. A pruned search that is compiled once for all fields. Times.
