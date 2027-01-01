# Step CA37R: fewer futile fours, and a direct count for what is left (1 January)

Source: `doc/TASK-AGDA-CA37.md`, CA37R (PR 1637). Starting commit `464081702d59badc3065e2cc0e5b19bd8c7f4da6`, which has CA37E, CA37F and CA37G. Report `doc/reports/REPORT-CA37R.md`. New files only, under `agda/clients/CA37R/`, `agda/test/refused/CA37R/` and `agda/ca37r/`, with their lines in `agda/caf3/inventory/CA37R.tsv`. All shared files are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Positive witnesses avoid futile exactness checks | `Client.Resolve.turn` with CA37F's `turn-unless` | `Right.no-four-then`; 15,135 of 17,324 fours in `recorded.txt` |
| Useful bounds are retained | `Client.with-excess`; `Parts.begun`, `seen` | `Right.within`, `excess-safe`; `Excess.with-excess-right` |
| The direct counter with a budget of its own | `Client.Budget`, `Parts.direct` | `Right.no-more-than`; `Controls.too-small`, `one-too-few` |
| On unresolved regions | `Parts.opened`, `pay` | `PartsRight.direct-safe`, `direct-ends`; `Controls`, section 4 |
| A named five alone never proves overlap | `on-from` uses the limits as they are | `Right.named-adds-nothing`; `Controls.not-for-named`; `NamedAdds` is refused |
| The chain pair, family 311, the held-out set | `Controls.told-apart`, `Family311`, `run.py` | `recorded.txt`, `times.txt` |
| Credit is preserved | Later turns go on | `Right.stays`, `enough-ends`; `run.py`, `in_turns` |
| No duplicate work | No choice twice in direct counting | `run.py`, `followed`. What the sum paid is solved again: report, section 5 |
| Coverage, fuel, order, multiplicity, status | Any blocks; enough is stated as a number of solves; equal blocks are different members; each limit is safe | `PartsRight.needed-at-first`; `Controls.the-same-five` |
| Smallest negative control with a passing neighbour | `NamedAdds`, `FoursAfterAll`, `TooEarly` | Agda refuses them |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA37R/{Parts,PartsRight,Apart,Client,Excess,Right,Controls,Family311}` | Verified core | None |
| `clients/CA37R/Program` | Executable support | `Char`, `String` for requests |
| `ca37r/Main` | Driver, outside both | `Agda.Builtin.IO`; postulate `interact` |
| `test/refused/CA37R/*` | Refused | None |

## Decisions, and what was rejected

**The change to direct counting is final.** Going back to the sum could only pay fours that can't give the number.

**Each region begins with the best safe limits for it.** They come from the ledger, and from the whole limits less what the others can have. So the sum's work isn't lost where the direct budget ends early.

**CA37E's theorem is proved again for five in any order.** Its own version wants the members in the order of the family, and CA37F's search starts from an anchor. Sorting the five would have needed a proof about sorting.

**Steps that CA36E keeps private are repeated in `Excess`, section 3.** Making them public would change a landed module.

**The joint blocks of the sum aren't kept.** The ledger has numbers only. Keeping blocks is a change to the ordinary client, which isn't this step's.

**No look for a five in each region.** One five is enough to know that fours can't help. The excess is added once, to the whole.

## Left open

Whether direct counting should come first, or after a small ordinary budget, and whether it is offered by name. Both are Tim's, after a measurement over all families.
