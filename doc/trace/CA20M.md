# Step CA20M: certify the price of a second generated guard (26 December)

Source: `doc/TASK-AGDA-CA20.md`, CA20M (PR 691). Starting commit `790d90cbdaf2f1a57158c51a9e8d1c71c5ebac54`. Report `doc/reports/REPORT-CA20M.md`. New files only, under `agda/clients/CA20M/`, `agda/test/refused/CA20M/` and `agda/ca20m/`, with their lines in `agda/caf3/inventory/CA20M.tsv`. CA13D, CA15E, CA18B, CA19G, CA19H, the runtime, the generator, shared modules, `check.sh`, CI and the pin are unchanged. Nothing is imported from CA20A.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| Start with CA18B's fee query and CA19H's `after-both` and `zero-decides` | The fee's generated tree and guard are CA18B's. `Status.along` is `after-both` for a generated tree and any order of the draws | Agda; report, section 3 |
| The structural condition on a generated two-draw tree | `Asked.asks-both`, read from the guard's sum; the premise that the two places are apart | `Controls.certified`, `Outside.partial-seen`, by `refl` |
| A direct exhaustion test | CA19H's `rule` | `Status.both-asked`, for all sums that meet the condition |
| A status theorem for the fee query | `Right.fee-status` | For all targets, bounds and fuels |
| Compose with its actual answers | `Client.with-fee`, `Right.fee-right` | Outcome equality with the generated search, also for all budgets |
| The exact scope of a reusable rule | `Right.status-right`; report, section 3 | CA11H's query is a second case, `change-status` |
| Target below the fee | `Controls.below-the-fee`, `fee-only` | By `refl`; compiled |
| Impossible high target | `Controls.too-high` | The same |
| A successful boundary and one unit short | `Controls.highest`, `boundary` | The same; refused `OneShort` |
| An early rejection that invalidates the bound | `Outside.partial`, generated | `no-rule-for-partial`; refused `NotAsked` |
| A shared key that invalidates it | `Outside.threefold`, generated; `same-place`, by hand | `no-rule-for-threefold`, `no-rule-for-same-place`; refused `PriceOfUses` |
| Generic settlement for uncertified cases | `Client.ending` | `Right.paid-right` holds for every sum; `partial-settled`; counted when compiled |

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA20M/{Asked,Status,Client,Right,Outside,Controls}` | Verified core | None |
| `clients/CA20M/Program` | Executable support, without `Agda.Builtin.Strict` | Characters and strings |
| `ca20m/Main` | Outside both, input and output | Its postulate `each-line` |
| `test/refused/CA20M/*` | Refused | None |

## Decisions, and what was rejected

**The condition is on the sum, and not on the tree.** To see from a tree that every path asks for both numbers, one has to walk it. The sum is small, and CA18B's `term-seen` ties it to the generated term.

**The theorem is about every sum, and not about the fee.** A proof for the fee alone would follow the same search. This one covers CA11H's query as well.

**The status is proved on a tree without its answers.** `blank` removes them, and `blank-status` shows that this changes nothing. So CA10F's lemmas about a draw apply as they are.

**An uncertified guard isn't refused.** The client settles it, and its theorem has no premise. So a caller can't get a wrong status by choosing a wrong guard.

**The condition is sufficient, and no price is given where it fails.** For `partial` the price depends on the target (`partial-early`, `partial-late`).

## Left open

A price for a guard that asks for one draw only. More than two draws. A certificate for the fee's source term, as CA11H's query has.
