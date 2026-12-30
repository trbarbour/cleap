# Report: step CA35B (a small language of questions about dependent draws)

30 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-AGDA-CA35.md` (PR 1507), CA35B · Trace [`doc/trace/CA35B.md`](../trace/CA35B.md) · Base `7e6261fac493e606c37f0c6597398a549b8a5fa4` · Sources [`agda/clients/CA35B/`](../../agda/clients/CA35B), [`agda/test/refused/CA35B/`](../../agda/test/refused/CA35B), [`agda/ca35b/`](../../agda/ca35b)

## 1. Answer

**A request about `bundle`'s x and y is answered with what it means, or it's refused with a proof that no names can say it.** `interpret-right` proves this for all requests, bounds, targets, every fuel and every supply. If the search ended, the outcome has exactly the rows that the request wants, in the search's order. If it was cut, it has some of them, in the same order.

**The exclusion in one branch needs a guard as soon as x can be 2.** The guard gives what a filter on the complete rows gives, before x and y are added up, with the same order and status at every fuel (`guard-is-filter`).

Nothing is installed.

## 2. The language

`bundle` draws x up to b, y up to x and z up to c. It returns (x + y, z) if x + 2y + 1 + 3z is the target t. A request is a list of statements, which all have to hold. Its meaning is a condition on x and y, and has no names in it.

| Kind | Statements | What the interpreter does |
| --- | --- | --- |
| Relative | y is (or isn't) x less k | always names, one set for all branches (`relative`) |
| Absolute, x settled | x is u, with any conditions on y that some y ≤ u meets | always names (`settled-bound`) |
| Absolute, x open | y isn't v | names if there are any; for "y isn't 1" with x up to 2 there are none, so it's refused |
| One branch | if x is u, y isn't v | names if there are any, or else the guard; alone it's never refused (`one-exclusion`) |

"x less k" stops at 0. So "y is x less 3" means y = 0 where x is at most 3, and "y isn't x less k" says nothing about y = 0.

The interpreter doesn't look at the form of a statement. It proposes answers from the meaning, and checks them for all x ≤ b and y ≤ x. `best` proves that the proposed answers are right if any are. So a failed check is a proof that there are none.

## 3. The guard and the filter

`except` is `bundle` with the test "x is u and y is v" behind the ordinary test, around the pair. It's translated and certified in the usual way. The test asks no question of its own.

`row-search` is the same search with x, y and z in its rows. `bundle` shows x + y and z of it (`bundle-is-shown`), and the guard shows the same after the filter. So the guard spares no questions.

## 4. A name in place of the guard

In the branch x = 1, "y isn't 1" has the name "y isn't x". Used in the whole search it does harm, with x up to 2 and z = 0:

| Target | Row | Name | Guard |
| --- | --- | --- | --- |
| 4 | x = y = 1 | gone | gone |
| 7 | x = y = 2 | **gone** | **(4, 0)** |

With x up to 1 the name is right, and the interpreter takes it.

## 5. Little fuel

- **What survives a cut:** every row that is shown is wanted, in the same order. Which rows are missing isn't known.
- With fuel b + b + c no search is cut (`ends`), so the rows are exactly the wanted ones.
- For instance, target 7 with z up to 1 has the rows (4, 0) and (2, 1). With fuel 3 only (4, 0) is shown, and the status is "cut". With x = y = 2 excluded, fuel 3 shows nothing and is cut (`some-rows`).
- **A name and a guard with the same meaning can differ in status.** With x up to 1 and one unit of fuel, the name ends and the guard is cut (`less-asked`). The rows of an ended search are the same.

## 6. Hidden x and y

- **With the target they can be read off.** y is t less (1 + 3z) less (x + y), and `recover` does it (`recovered`). So two rows for one target that look the same are the same (`same-row`).
- **Without the target they can't.** (2, 0) comes from x = 2, y = 0 for target 3, and from x = y = 1 for target 4. `no-reader` proves that no function of the pair alone gives x and y.

This holds for `bundle`'s weight. A query that shows only x + y and pays only for x + y would lose them even with the target.

## 7. Limits

- **One guard at most.** The interpreter takes out the first exclusion only. If the rest has no names, the request is refused, though a second guard could answer it. The proof that comes with a refusal is about names, not about guards.
- "y isn't 1" with x up to 2 is refused, but the two exclusions "not (1, 1)" and "not (2, 1)" are answered, by one guard and one name (`together`). The interpreter doesn't rewrite the first form into the second.
- **A request that nothing can meet is refused** (`nothing-fits`), since every draw gives some number.
- There are no statements about z. Bounds and targets are numerals.
- Making a plan tests about b² pairs, several times. No program was compiled and nothing was timed.

**Three refused files,** each with an accepted twin: `NotSupported`, `NameForGuard` and `SameStatus`.

## 8. Reproducing this

- The audit: `agda/caf2/run.sh roots $(cat agda/ca35b/roots.txt)`. Inventory: `agda/caf3/inventory/CA35B.tsv`.
- The study's whole check: `CLEAP_AGDA_BASE=7e6261fac493e606c37f0c6597398a549b8a5fa4 agda/scripts/check.sh`. CI runs all of it.
- `Guarded.agda` repeats the private part of CA34A's `Bundle.agda`, with any pair behind the test. The rest of CA34A, CA33B and CA33Q is used as landed. No unresolved assumption.
