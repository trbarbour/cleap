# Report: step CA35Q (names and guards in one caller)

30 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA35.md` (PR 1507), CA35Q · Trace [`doc/trace/CA35Q.md`](../trace/CA35Q.md) · Base `ec83b0abe06820b6ff75f48fad27658b4c8aeeb2` (has CA35A and CA35B) · Sources [`agda/clients/CA35Q/`](../../agda/clients/CA35Q), [`agda/test/refused/CA35Q/`](../../agda/test/refused/CA35Q), [`agda/ca35q/`](../../agda/ca35q)

## 1. Answer

**One function, `ask`, takes a request in CA35B's language and replies with all rows, some rows, or "unsupported".** `kept` proves what each reply promises, for all requests, bounds, targets, every fuel, supply, solver budget and path:

| Reply | Promise |
| --- | --- |
| `complete rows` | exactly the wanted rows, in the search's order |
| `incomplete rows` | some of them, in the same order; the fuel was used up |
| `unsupported` | no names can say the request, and the interpreter found no way with one guard |

The first promise of `unsupported` is proved. The second one only says what was tried. With b + b + c units of fuel no reply is incomplete (`enough`).

**A name and a guard for the same exclusion first differ at x up to 2, target 4.** There "if x is 2, y isn't 2" as a name takes the row x = y = 1 too.

Nothing is installed.

## 2. Two routes, one client

Both go through CA31B's settled client, as in CA35A.

- **Names** go to `bundle`'s own offer. The solver gets the three draws and leaves out subtrees.
- **A guard** goes to an offer for CA35B's `except`. The producer has **no package** for it, since it wants a pair of sums right behind the test (`two-routes`). So the client makes the ordinary search. The rows and the status are right, but the solver doesn't help.

So the caller takes names where there are any. A package for guarded queries would need another form in `CA19F.Program`, which is a shared interface.

## 3. The smallest divergence

The exclusion is "if x is u, y isn't v", with 1 ≤ v ≤ u ≤ b. The preset is the name of y = v in the branch x = u, "y isn't x less (u - v)". It acts in all branches.

| x up to | Target, with z = 0 | u, v | Preset | Guard |
| --- | --- | --- | --- | --- |
| 1 | any | 1, 1 | right | the same rows (`agree-at-1`) |
| 2 | 0 to 3 | all three | | the same (`below-4`) |
| **2** | **4** | **2, 2** | **nothing** | **(2, 0)** |
| 2 | 7 | 1, 1 | nothing | (4, 0) |
| 2 | 5, 7 | 2, 1 | | the same (`later-ones`) |

- With x up to 0 there is no such exclusion.
- For x up to 1 the agreement is proved for every target, every bound of z and every fuel at which both searches end. The guard is right for all bounds and exclusions (`guard-right`).
- A row with z ≥ 1 pays at least 4. So a larger bound of z changes nothing below target 4. That is arithmetic by hand, and the closed cases have z = 0.

## 4. Unsupported requests

| Request, x up to 2 or 3 | Why | What to ask instead |
| --- | --- | --- |
| y isn't 1, x open | its depth differs from branch to branch | settle x, or exclude it branch by branch (`instead`) |
| not (2, 2) and not (3, 3), x up to 3 | needs two guards | no other form found |
| x is 1 and x is 2 | nothing meets it, and names always leave something | |

An unsupported request never gets rows. "Exclude it branch by branch" works for x up to 2, with one guard and one name.

**Three refused files,** each with an accepted twin: `PresetForGuard`, `CutIsComplete` and `Weakened`.

## 5. Limits

- The limits of CA35B stay: one guard at most, no statements about z, numerals as arguments.
- An `incomplete` reply doesn't say which rows are missing, or whether there are any.
- No program was compiled and nothing was timed. That the guard's route has no solver follows from the types.

## 6. Reproducing this

- The audit: `agda/caf2/run.sh roots $(cat agda/ca35q/roots.txt)`. Inventory: `agda/caf3/inventory/CA35Q.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=ec83b0abe06820b6ff75f48fad27658b4c8aeeb2 agda/scripts/check.sh`. CI runs all of it.
- No unresolved assumption. CA31B, CA35A and CA35B are used as landed.
