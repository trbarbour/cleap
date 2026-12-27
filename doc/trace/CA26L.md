# Step CA26L: a generated two-denomination offer (26 December)

Source: `doc/TASK-AGDA-CA26.md`, CA26L (PR 975), and Tim's request of 26 December, 22:43 UTC. Starting commit `aa683e364f5bcb4fb99c9f21cb377e7c0590e88b`. Report `doc/reports/REPORT-CA26L.md`. New files only, under `agda/clients/CA26L/`, `agda/test/refused/CA26L/` and `agda/ca26l/`, with their lines in `agda/caf3/inventory/CA26L.tsv`. The shared registry, shared modules, earlier studies, the generator, `check.sh`, CI and the pin are unchanged.

| Requirement of the brief | Met by | Verified by |
| --- | --- | --- |
| The landed source language and generation commands, with private output | `Query.offer`, `turned`, `swapped`, through `certify` and `derive` on a registry of this step's own | Agda |
| A certified offer with both coefficients above 1 | `Query.translated`, `certified` | Agda, for all inputs |
| The landed draw prices | `CA24G.Price.price` in `Right.offer-is` | The same |
| Membership against the generated query | `Right.member-to`, `member-from`; for the source term `source-to`, `source-from` | The same |
| Ordered bounded solutions | `Right.payments-to`, `payments-from`, `payments-ordered`, `answers-are` | The same |
| Status | `Right.status-is` | The same |
| The tie at 9 with both bounds 3 | `Controls.tie`, `tie-found` | `refl` on the generated program |
| A control that changes the draw order | `Query.turned`; `Right.turned-answers`, `turned-status`; `Controls.tie-turned`, `order-shows`; refused `DrawOrder` | Agda; Agda's error |
| No edit of the registry | The diff has new files only | `git diff` |

The syntax didn't block, so no rejected source and no hand-written bridge are given.

## Audit classes

| Path | Class | Builtins beyond the core list |
| --- | --- | --- |
| `clients/CA26L/{Query,Closed,Model,Right,Controls}` | Verified core | None |
| `test/refused/CA26L/*` | Refused | None |

No module declares a primitive or binds a builtin (PR 756).

## Decisions, and what was rejected

**A worth is repeated use, and not a new source function `times`.** A product would need a translation by hand. Addition has one.

**One proof for all guards of this shape.** CA23N's proof has each number once. Here a number is used any number of times, so three queries need no three proofs.

**The third query was added** when the control with only the bindings exchanged turned out to change nothing. It is kept as a theorem.

## Left open

The connection with CA25L's fast list and CA25M's updates, once they are in `main`. Three worths.
