# Step CA36R: fourth intersections with their own budget, after an ordinary count (31 December)

Source: `doc/TASK-AGDA-CA36.md`, CA36R (PR 1571). Starting commit `a0f7454ef666a74a5a3af12fc1b16250b1a5271d`, which has CA36E (PR 1584) and CA36F (PR 1605). Report `doc/reports/REPORT-CA36R.md`. New files only, under `agda/clients/CA36R/`, `agda/test/refused/CA36R/` and `agda/ca36r/`, with their lines in `agda/caf3/inventory/CA36R.tsv`. All shared files are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Fours only for unresolved candidates | `Client.fours` pays what CA36E's verdict still lacks | `Once.goes-on₄`; the account looks at each four |
| Grouped solves | `Client.pay₄` with a plan of CA36F | `Right.any-groups`; `recorded.txt`, the ways by frequency, by prefix and with fresh joins |
| A separate budget | A turn has two budgets | `Once.within`; `Controls.too-small` |
| The corrected answer | `Client.look` reads CA36E's verdict | `Right.settled-is`, `fours-end`; `After.around` |
| Safe fallback | `closed-by` with `at-least` after each payment | `Right.safe`, `narrower-than`; `TooSmall` is refused |
| No repeated payment | `Client.pay` skips what is known | `Once.threes-once`, `fours-once`, `After.nothing-twice`; `PaidTwice` is refused |
| The ordinary limits meet first (review) | `Client.look-if` | `Controls.nothing-to-do`; the first load of `recorded.txt` |
| Ordinary limits and direct counting on held-out families | `Program`, `run.py` | `recorded.txt`, `times.txt` |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA36R/{Client,Once,Right,After,Controls}` | Verified core | None |
| `clients/CA36R/Program` | Executable support | `Char`, `String` for requests |
| `ca36r/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA36R/*` | Refused | None |

## Decisions, and what was rejected

**A step after the client, not a new client.** It starts from a ledger and limits, and its theorems ask only that these are sound. `After` shows that CA35S's client gives such ones. A change inside that client would need its proofs again, and each caller would pay for reading fours.

**Two budgets, not one credit.** A four is worth nothing while a pair or triple is lacking. So pairs and triples come first, and neither budget is used for the other.

**Five that share end the count.** Then the sum with fours can't give the number (`CA36E.Fifth.thin₅-if-exact`), and no more is paid. Going on with fives would be the next correction, and wasn't asked.

**Direct counting stays an explicit request.** The step never starts it.

**The lists of what was paid stay with the count.** They are what `threes-once` and `fours-once` speak of, and a caller can show them.

## Left open

Whether the step is offered beside the installed client is Tim's to decide. A cheap sign that five blocks share a tuple, before the fours are paid, would save most of what is wasted now.
