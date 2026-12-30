# Report: step CA35A (first answers for a dependent draw, through a client that settles)

30 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA35.md` (PR 1507), CA35A · Trace [`doc/trace/CA35A.md`](../trace/CA35A.md) · Base `7e6261fac493e606c37f0c6597398a549b8a5fa4` · Sources [`agda/clients/CA35A/`](../../agda/clients/CA35A), [`agda/test/refused/CA35A/`](../../agda/test/refused/CA35A), [`agda/ca35a/`](../../agda/ca35a)

## 1. Answer

**A landed client already takes CA34Q's derived answers and gives exactly the outcome that CA34A's loops describe.** It's CA31B's `settle-tried`. `settled-right` proves it for all answers, bounds, targets, every fuel, supply, solver budget and path: the same rows in the same order, as often, with the same status.

**What the client says before it settles is right too, but can be open.** The rows are already the final ones (`quick-rows`). A status that is told is the final one (`told-is-settled`). "Unknown" says nothing: it stands both where the search ended and where it was cut.

Nothing is installed, and no client got a new operation.

## 2. Which client

| Client | Takes decisions? | For `bundle`? |
| --- | --- | --- |
| Installed `CA19F.Client` | no | without decisions only |
| `ask-chain-after` in `CA19F.Certified` | yes | no: it asks for evidence that the draws are independent, and y goes up to x (`test/refused/CA30A/Dependent`) |
| **`settle-tried` (CA31B)** | yes | **yes, for any offer** |
| `ask-joined` (CA31Q), the same with a hunt for a path | yes | yes (`hunting-right`) |

`through` is the general statement: any function of decisions that gives the ordinary search's outcome gives the loops' outcome once it gets the derived names.

## 3. The route

`the-route` proves for all arguments and supplies that the offer isn't answered by the ordinary search. The generator's package is used, the target is read as the number t, and the solver gets the three generated draws (`its-draws`). `route-taken` proves that the route stays the same kind after the answers. These are taken in the three numbers before the search begins. For instance, with "x is 2" the draw of x is the numeral 2 (`taken`).

## 4. Closed cases

x is at most 2. A row (x + y, z) pays x + 2y + 1 + 3z. "Not equal" is the answer "y isn't x", which is depth zero in all branches.

| Target, bound of z, fuel | Answers | At first | Settled |
| --- | --- | --- | --- |
| 4, 0, 9 (x = y = 1) | none | | (2, 0), ended |
| 7, 0, 9 (x = y = 2) | none | | (4, 0), ended |
| **4 and 7**, 0, 9 | not equal | | **both nothing**, ended |
| 5, 0, 9 (x = 2, y = 1) | not equal | (3, 0), ended | (3, 0), ended |
| 5, 0, 2 | not equal | (3, 0), **unknown** | (3, 0), **ended** |
| 9, 0, 1 | not equal | nothing, **unknown** | nothing, **cut** |
| 5, 0, 1 | not equal | nothing, cut | nothing, cut |
| 9, 0, 0 | x is 2, not equal | nothing, cut, by the path | nothing, cut |

- **One answer takes two rows with different y.** Whoever means "y isn't 1" loses target 7 as well. That is CA34A's restriction seen from the client, and CA35B is about it.
- **Settling visits skipped subtrees.** With target 9 and z = 0 the first search visits nothing, and all 20 nodes come from the settling (`all-skipped`). With z up to 2 and fuel 3 it stops at the first cut: 7 of 26 skipped nodes (`some-skipped`).
- **Names of another supply do harm here too** (`supplies`): the row (2, 1) comes back.

**Three refused files,** each with an accepted twin: `UnknownIsCut`, `OneValue` and `OtherSupply`.

## 5. Limits

- One query, with numerals as arguments, and CA34A's questions only.
- No row of `bundle` can occur twice, since x + y and the target fix x and y for each z. The theorem compares whole lists, but this query can't show a repetition.
- No program was compiled and nothing was timed. The node counts are those of the model.

## 6. Reproducing this

- The audit: `agda/caf2/run.sh roots $(cat agda/ca35a/roots.txt)`. Inventory: `agda/caf3/inventory/CA35A.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=7e6261fac493e606c37f0c6597398a549b8a5fa4 agda/scripts/check.sh`. CI runs all of it.
- No unresolved assumption. CA31B, CA31Q, CA34A and CA34Q are used as landed.
