# Step CA37G: a budget for direct counting (31 December)

Source: `doc/TASK-AGDA-CA37.md`, CA37G (PR 1637). Report `doc/reports/REPORT-CA37G.md`. Starting commit `d9903a84b871aaf2d4d1d959928b16f54725d6b1`. New files only, under `agda/clients/CA37G/`, `agda/test/refused/CA37G/` and `agda/ca37g/`, and `agda/caf3/inventory/CA37G.tsv`. The step imports landed modules only. Those, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| R1. A proved empty joint block drops every extension | `after-meet` | `after-holds`, `nothing-in-both`; `skipped`; the model's list of solved choices |
| R2. Exact at completion | `Holds` | `counted-right`, `one-turn`; `StopsEarly` refused; 10,000 compiled families |
| R3. Sound limits on exhaustion | `low-of`, `high-of`, `look` | `around`, `unknown-around`; `too-small`, `found-counts`; each turn of the compiled families |
| R4. Failed joint solves are accounted for | `empty` beside `paid` | `charged`, `in-parts`; `EmptyIsFree` refused |
| R5. Resumed work is accounted for | `Work` is a value, `go` | `in-parts` for the work; `less-in-turns` for `turn`, which can pay less; `PaidAgain` refused |
| R6. Natural-number identities that justify each subtraction | One subtraction, from the member's own number | `one-member`, `shared-inside` |
| R7. Repeated blocks | A covered block ends its part | `same-five`, `same-four`; `recorded.txt` |
| R8. An empty image | Left out by `members` | `with-none`; `recorded.txt` |
| R9. All overlapping, twelve separate rings, long hidden chains | `Packed` | `recorded.txt`, `times.txt` |
| R10. Time and memory capped | `HEAP`, and the limit in `timed` | `run.py` |
| R11. Demand beside the ordinary route and the unproved reference | Letters `o`, `F`, `S` of CA36R's program | `recorded.txt` |

## Audit classes

| Path | Class | Options | Builtins beyond the core list |
| --- | --- | --- | --- |
| `clients/CA37G/{Walk,Packed,Turns,Right,OfBlocks,Controls}` | Verified core | `--safe --cubical-compatible` | None (`agda/caf2/run.sh roots`) |
| `clients/CA37G/Program` | Executable support | `--safe --cubical-compatible` | Characters, strings, `Agda.Builtin.Strict` |
| `ca37g/Main` | Isolated driver | `--cubical-compatible`, one postulate for input and output | IO |
| `test/refused/CA37G/*` | Refused, outside both | The core's | None |

## Decisions, and what was rejected

**The first member less what the others show of it (R2, R6).** The usual sum over all choices adds and subtracts in turn, so it needs two sums or signed numbers, and says nothing before it ends. Here each subtraction is inside one member, and the limits of an unfinished part can be put into the same formula (R3).

**The rest of the work is data, and not a function (R4, R5).** A continuation would be shorter. But then a stopped count couldn't be looked at, and its limits and needs couldn't be defined by its shape.

**The walk knows members and a solve, and not blocks (R1, R2).** `Right` asks for three laws: the number is right, `nothing` means nothing in common, and otherwise the result shows what both show. So another representation can be used without a new proof about counting.

**A small block after each solve (R9).** The joint blocks could be carried on whole, as in the unproved count. That is a little faster where conditions are few. But for nine overlapping blocks it takes 2,483 ms and 502 MB, and not 26 ms and 2.2 MB.

**A covered member is seen by its number (R7).** To compare the blocks themselves would need a decision whether two show the same. The joint block is inside the member, so the same number is enough.

**Nothing is paid in advance (R4).** To solve all pairs first would tell which blocks are apart. The walk meets each pair when it needs it, and pays the same for it.

**Single blocks are solved outside the budget.** Without their numbers there would be no first limits, and their cost is one solve each.

## Later: the beginning with a cap, by name (2 January 2027)

Step CA38R compared this count with and without step CA38D's cap 2^j. Tim chose on 2 January to offer the count with the cap by name. It is `CA37G.Capped`. `unknown` stays the default, and its values don't change.

| Requirement | Met by | Verified by |
| --- | --- | --- |
| Better limits if the budget ends early | `capped`, which cuts the upper limit once before the first solve | `capped-low`, `never-wider`; `CappedControls.ring`; the comparison of CA38R |
| The number is between the limits | | `capped-around`, for every family and every list of budgets |
| A user can tell that the count is over | The limits meet | `capped-met` |
| What is enough stays enough | | `capped-enough` |
| No more is solved | | `never-dearer`, for every list of budgets; `CappedControls.full` |
| Nothing is solved twice | The walk is CA37G's | `capped-pays`, `paid-once` |
| Used like the default | The same `State`, `turn` and `turns` | `CappedControls.between`, `between-right` |
| The default is still another one | | Refused `CappedIsDefault` |

`Capped`, `CappedRight` and `CappedControls` are in the verified core, without builtins beyond the list. `CappedControls.as-studied` says that this is the count whose limits, solves and times `doc/reports/REPORT-CA38R.md` gives.

**Not in place of `unknown`.** The cap is never worse in limits or solves, but it makes no count that ends faster, and how often unions are nearly full isn't known. So a caller chooses.

**No cap for limits that are handed over.** CA38R has it, after the ordinary client. There it isn't proved that the limits are never wider, and 63% of the direct solves are repeated. So it stays a study.

**A dependency to maintain.** `Capped` imports `CA38D.Cap`, and `CappedRight` also CA38D's and CA38G's theorems. A change to one of these is a change to this offer. No other module of CA37G imports the three, so there is no cycle.
