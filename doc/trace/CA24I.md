# Step CA24I: many blocks, with the status on demand (26 December)

Source: `doc/TASK-AGDA-CA24.md`, CA24I (PR 866). Starting commit `01be3ec847ba15075c2f918e327ed5881e20bc81`. Report `doc/reports/REPORT-CA24I.md`. New files only, under `agda/clients/CA24I/`, `agda/test/refused/CA24I/` and `agda/ca24i/`, with their lines in `agda/caf3/inventory/CA24I.tsv`. CA13H, CA15A, CA19B, CA23G, the runtime, the generator, shared modules, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| A private client of CA23G that can request a page, continue it or ask for the global status | `Session.page`, `ask-status`, `replies`; rows by CA23G's `first-in` and `next-in` | `Right.first-page`, `same-status`: the first page and the status are those of CA23G |
| The pricing work that is left is shared across repeated status calls | The session keeps the status of the priced blocks, the paid ones, and those without a price | `Right.asked-once`; the runner demands one price for each block at most |
| No valuation that wasn't requested | `price-on` calls no solver. The next valuation is made with the next page | The runner demands the exact number of rows, and none for a status |
| Agreement with CA19B for arbitrary finite schedules | `Right.served-store`, `served-search` | Every plan, fuel, decisions and schedule |
| First only, status first, page then status twice, full demand on 60 productive or refuted blocks | `run.py`, `CASES`, `SCHEDULES` | `recorded.txt`, `measured.txt` |
| Detect a forced reversal | `Controls.all-made`, way `e` | `first-the-same`: no proof can tell. The runner demands that every row is made |
| Detect a second traversal | `Controls.twice-served`, way `r` | `twice-right`: the same replies. The counts of prices and of steps to the next row differ |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA24I/{Session,Right,Controls}` | Verified core | None |
| `clients/CA24I/Program` | Executable support | `Char`, `String` for requests |
| `ca24i/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA24I/*` | Refused | None |

## Decisions, and what was rejected

**Pricing for the status stops at the first block that isn't paid.** Then the status is `cut`, whatever comes after it. The blocks behind keep no price until a page gets there.

**The paid blocks are kept with their decisions.** Without them a page after the status would price them again. The unpaid ones are dropped, since they have no answers.

**The session holds the row that was shown last**, and not the next one. So the next row isn't made before it is asked for, under any order of evaluation.

**A page gives its answers and the next session in one run.** Two functions, one for each, would be simpler to prove, and go through the page twice. That is CA23G's `ask` and `later-on`.

**The specification is the outcome as a whole.** `expected` cuts pages from CA19B's list, and repeats its status. So the theorem speaks of any mixture of requests, and needs no rule about their order.

## Left open

Adoption by a caller of CA19B. A saved session.
