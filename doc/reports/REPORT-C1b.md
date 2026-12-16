# Report: step C1b (witnesses, exact stores and one work account)

16 December 2026 · brief: `doc/TASK-C1b.md` · design: `doc/DESIGN.md` D36, D14, D23 · code: `KicsLean/Constrained.lean`, `KicsLean/ExactStore.lean` (new), `KicsLean/Solver.lean`, `KicsLean/Fair.lean`, `KicsLean/FairSound.lean` · tests: `Cleap/Tests/Constrained.lean`, `Cleap/Tests/ExactStore.lean` (new), `Cleap/Tests/Solver.lean`, `Cleap/Tests/Fairness.lean` · PRs 56, 57 and the next one · design advice for C1b.2 from Fable (no escalation)

All parts are done: C1b.0 to C1b.5. The headline results:

> **A store model is not a witness, and the bridge no longer says otherwise** (D36). `positive` with `x = 0` is never labelled witnessed, for every solver and solver fuel (`positive_x0_never`). A witnessed answer has an instance under one valuation that satisfies the map and the atoms (`Refining.witnessed_sound`, `Refining.witnessedX_sound`). An exhaustive constrained result has only witnessed answers, and each of them is present (`Refining.bridge_exhaustive'`, `Refining.bridgeX_exhaustive'`).

> **The exact store has both directions** (`exactStore_law`). For a well-scoped map whose Peano part is compiled, and atoms over the listed columns, the exact store and the atoms have a model if and only if one coherent valuation satisfies the map, reads the listed variables as naturals and satisfies the atoms. On the exact store, `positive` with `x = 0` is closed by a checked certificate (`x4_certificate`, `t3_closed`).

> **One work account** (`solve_leaves_le`). With budget `f` the driver returns at most `f + 1` leaves for every solver. The per-branch fuel of step C1 gave `2 ^ 10` leaves at fuel 10 (`t8_account`).

Every theorem depends on at most `propext` and `Quot.sound`, and the axioms are pinned.

## 1. Status

| Criterion | Status |
| --- | --- |
| Every check of `doc/CHECKS.md`; axioms pinned | Met |
| C1b.0, C1b.1: R0–R3, T1, T2, T6, the relaxed halves of T4 and T5 | Met (PR 56) |
| C1b.2: X1–X4, T3, T7 | Met, with X3 split into X3a (proved) and X3b (not claimed, §3) |
| C1b.3: B1, T8 | Met |
| C1b.4: T9 | Met |
| C1b.5: T10 | Met |
| TRACE §23; this report | Met |

| Id | Theorem | Axioms |
| --- | --- | --- |
| R0 | `positive_x0_never` (every solver and fuel), `positive_x0` | pQ; none for the run |
| R1 | `Refining.witnessed_sound` (relaxed), `Refining.witnessedX_sound` (exact) | pQ |
| R2 | `Refining.bridge_exhaustive'`, `Refining.bridgeX_exhaustive'` | pQ |
| R3 | `coversC_bridge_iff`, `Refining.bridge_complete`; also `coversC_bridgeX_iff`, `Refining.bridgeX_complete` | pQ |
| X1 | `exactStore_sound` | pQ |
| X2 | `exactStore_complete` | pQ |
| W6 | `exactStore_law` (both directions with the atoms) | pQ |
| X3a | `exact_pins_add`: on the exact path the pins of any model are added | pQ |
| X4 | `x4_certificate`; `x4_relaxed_open` for the contrast | none |
| B1 | `solve_models_iff` (statement unchanged), `solve_leaves_le`, `solveW_leaves_le`, `solveW_left_le` | pQ |
| W10 | `Refining.searchOver_nil`, `Refining.searchOver_ne_nil` | none |

| Test | Theorem | Result |
| --- | --- | --- |
| T1 | `positive_x0` | store model `[0, 0]`, undecided |
| T2 | `alias_x0y1` (relaxed), `t2_closed` (exact) | store model; closed, exhaustive and empty |
| T3 | `t3_closed` | closed, dropped, exhaustive and empty |
| T4 | `positive_x2_relaxed`, `t4_exact`, `t4_covers`, `t4_large` | `[2, 0]` stays a store model; exact: witnessed `[2, 1, 1]`, exhaustive; `x = 50` witnessed at search fuel 1 |
| T5 | `positive_ge1`, `t5_exact` | witnessed for one model, atoms and the search's own map kept |
| T6 | `t10_shape`, `t11_shown` | labels now `witnessed` |
| T7 | `t7_pair` | no exact store; at most a store model, undecided |
| T8 | `t8_account` | 11 leaves, budget spent; old driver 1024 leaves |
| T9 | `t9_refused`, `t9_refusal` | refused, `atomOutOfRange 1` |
| T10 | `t10_no_stages` | a budget cut, not exhaustive |

## 2. Design findings

1. **The exact store's law needs no sort context and no `Compatible`** (asked by the brief). X1 and X2 hold from well-scopedness of the map, scoped and distinct listed variables, and the validated closure check. The proof of X2 builds no valuation by hand: it pins every undecided interned ID to its column's number, and each pin lands on a fresh hole, so the binding is added as it is (`addBinds_chain`, `addBinds_pins`). The pinned map is well-scoped, so `exists_model` gives one valuation, and a rank induction over the store's equations reads every interned ID as its number (`pinned_decode`). The sort context is used only to keep a pair-sorted or unsorted ID out of the store (W7, L14). The laws ignore it.
2. **Closure is validated, not proved.** The raw chain from a listed variable is a single path, so interning needs no worklist. The store is built only if every interned entry is the empty entry, zero, a successor whose child is interned, or an alias whose target is interned (`entryOK`). If fuel is short or an entry is outside the Peano part, the store is not built. So no fuel-sufficiency lemma is needed.
3. **One column per distinct ID, not per canonical ID** (a deviation from W5's letter). Aliases are emitted as equalities. The models are the same, and no canonicalisation is needed. After a Codex finding, chain IDs are deduplicated before columns are assigned. Without that, two listed successors whose children alias one hole got ten columns for five IDs (`twoSucc_width`).
4. **The relaxed fallback is capped at a store model** (W7, a Codex finding). Without the cap, a pair-sorted `x` with `x ≥ 1` was witnessed and exhaustive through the relaxed path's own lift. The relaxed `bridge` keeps step C1b.1's behaviour. `bridgeX` labels its fallback answers at most `storeModel`.
5. **X3 splits.** X3a is map-level and unconditional: on the exact path, lifting a model never fails (`exact_pins_add`). X3b would say "a checked model on the exact store is always labelled witnessed". It also needs the program to have a value under the pinned map (`hasValue`). That needs a law, not in the code today, saying that refining a reported answer's map keeps a value. A proposed home is `Completes` (outside this step's files): if `probe D t = value a`, `t` is good and `D'` extends `D` by well-scoped bindings, then `probe D' t` is a value. Fable expected the check to cut for a model above the search fuel; on `positive` it doesn't (`t4_large`, `x = 50` at fuel 1), since the value is the hole itself. A program whose value inspects the pinned variable may differ.
6. **The exact path depends on W9.** `envAt` reads 0 beyond the listed variables, so an atom over a private column would be read wrongly. `constrained` refuses such a query, and the exact theorems take `atomsWithin` as a hypothesis.
7. **The work account is threaded by an explicit depth.** `solveW d b` recurses structurally on `d` and spends `b`. `solve` starts with `d = b`, so the depth never runs out first. "Calls at most the budget" is by construction: each solver call spends one unit. The theorem proved is about leaves, which is what the old driver got wrong.
8. **No stage run reports a budget cut.** `searchOver` and `searchFair` start from `Flags.noRun`, which has `budgetCut` set. Any stage replaces it. `Refining.search` is unchanged, and `search_eq_searchOver` still holds, since `rounds k` is never empty.

## 3. Choices the brief left open

- The exact bridge is a new function (`bridgeX`, with `constrained` as the refusing entry point), and the relaxed `bridge` stays. Making `bridgeX` the only bridge is a one-line change once callers supply a sort context.
- The witness on the exact path is the pinned map itself (`labelExact`). The relaxed path keeps step C1b.1's `fixesAll` check, which is false once a model has private columns.
- `Refusal` names the first out-of-range atom by position.

## 4. Cost of the exact store

There is one column per distinct ID reachable from the listed variables, at most `|vars| + |D|` of them. Atoms are emitted once per distinct ID: one sign atom, plus one equation for an alias, zero or successor. So the store has at most `2 · columns` atoms, against the relaxed store's `|vars|` sign atoms plus fixed numerals. For `positive` that is 3 columns and 5 atoms. The box solver's search is exponential in the width, so width matters (finding 3).

## 5. What atoms inside the search node would need

`Constraint.atom` (C3) would have to carry the exact store incrementally. Each binding the search adds becomes one equation, and the pins of X2 are exactly the bindings a search step would add. So `addBinds_chain` and `pinned_decode` are the lemmas to reuse. The node would also need the work account of C1b.3 shared with the search's node budget (D23: three separate accounts today), and the X3b value law, so that an answer can be labelled witnessed when it is reported.

## 6. Also in these PRs

At the coordinator's request, the test modules Fairness, Cost, Solver, Exhibits, Constrained, Capability and ExactStore now come under the audit (`Cleap/Tests/Audit.lean`). The pin was re-counted. Their generated declarations pass all three checks.
