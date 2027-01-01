# Step CA37D: each region asks its own probes (31 December)

Source: `doc/TASK-AGDA-CA37.md`, CA37D (PR 1637), and Tim's request of 31 December, 20:19 UTC. Base `d9903a84b871aaf2d4d1d959928b16f54725d6b1`, which has CA35S and CA36D. Report `doc/reports/REPORT-CA37D.md`. New files only, under `agda/clients/CA37D/`, `agda/test/refused/CA37D/` and `agda/ca37d/`, with their lines in `agda/caf3/inventory/CA37D.tsv`. CA35S, CA36D, shared modules, the generator, `check.sh`, CI and the pin are unchanged. Nothing of CA37L or CA37H is used.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Use CA36D's proved separation | `Turns.ask-by-region` reads `Regions.regions`; `Accounts.passed-on`, `nothing-lost` use `exactly-once` | `run.py` works the regions out again before each probe |
| Continue when one region names four and another could still close | `Turns.next-turn`; `Right.when-left`, `each-on-its-own` | `region-by-region` against `stopped-early`; refused `BlockedStaysOpen`; `recorded.txt`, one blocked region |
| A global budget and payment ledger | CA35S's `Probing` with one state; `Right.any-parts` | `run.py`, budgets cut at random, in parts |
| Recompute membership on a split | Regions are read from the ledger before each probe and never kept | `before-the-split`, `at-the-split`; `run.py`, 706,678 weighted splits between probes |
| Transfer credit explicitly | A payment is booked to a member; `Accounts.passed-on`, `Right.regions-paid` | `at-the-split`, `in-the-end`; refused `NotPaidByEach`; `run.py` adds up each region's payments |
| Safety | `Right.around-parts`, `union-between` | `run.py` checks the number of each union |
| No repeat payment across turns | `Right.no-repeat`, `blocks-pay-once`; `Own.worth-same` | `run.py` looks at all paid questions |
| A fair rotation | `Turns.in-rotation`; `Accounts.whose-turn`, `one-ahead` | `both-orders`, `stays-first`; `run.py` checks whose turn it is |
| The smallest region first | `Turns.smallest-first` | The same |
| Twelve regions, one blocked, a late bridge | `run.py`, `region_loads` | `recorded.txt`, `times.txt` |
| Information per probe, and elapsed time | `run.py`, `told` and `measured` | The same |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA37D/{Own,Turns,Client,Accounts,Right,Controls}` | Verified core | None |
| `clients/CA37D/Program` | Executable support | Char, String |
| `ca37d/Main.agda` | Outside both classes: input and output | IO |
| `test/refused/CA37D/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**The new certificate is one of CA35S's kind, so its client and its theorems serve as they are.** Rejected: a client for each region, with a budget of its own. It would need a rule for sharing a budget, and unused shares would have to be given back.

**Payments are booked to members.** Rejected: a count for each region. At a split it would have to be divided, and any rule for that is a choice. The sum over members needs none, and nothing is lost or counted twice.

**A policy is a rank from size and payments, and the least rank asks.** Both orders are one line each, and all theorems but `one-ahead` hold for any rank.

**With one region CA35S's certificate for the whole ledger is asked,** not one for a copy with other names. So nothing is copied, and all is as in CA35S.

**A place is kept for each region under its list of members.** After a split no list is the same, so the parts start anew. Rejected: to pass places on. The questions would need new names, for a saving of readings only.

**The client's rounds stay in front, and can be left out for a trial** (the parameter `last` and the list of steps). Only so splits between probes could be tested.

## Left open

- To keep the narrowest of all results, and to read again only the region that changed: CA37S.
- An order by the work that is left, not by size.
- Questions in a region that could narrow its limits although four of its blocks share too much.
