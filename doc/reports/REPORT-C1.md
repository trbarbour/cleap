# Report: step C1, first slice (checked constraint steps)

16 December 2026 · brief: `doc/TASK-C1.md` (written with design advice from Fable) · code: `KicsLean/Linear.lean`, `KicsLean/Solver.lean`, `KicsLean/Constrained.lean`; tests `Cleap/Tests/Solver.lean`, `Cleap/Tests/Exhibits.lean`, `Cleap/Tests/Constrained.lean`; review `doc/REVIEW-D23-25.md`

ADOPTION's C1 (solvers, capsules, ordered collections, parallel search, optimisations) is several units. This slice does the solver side: parts C1.R and C1.0–C1.6 are done. Capsules (C2), atoms inside the search (C3), parallel search (C4) and more theories (C5) remain, and C2 waits on Tim's decision of `doc/REVIEW-D23-25.md`. The headline results:

> **The checked driver** (`solve_models_iff`). For *every* solver, fuel and store, `ρ` models the store iff it models the store of some leaf that is not closed. Only the checkers are trusted; a solver that lies about closure gets unresolved leaves (`t6_liar`).

> **Coverage with atoms is preserved** (`coversC_bridge_iff`). Attaching atoms to a query's answers drops only answers with no instance that satisfies the atoms, whatever the solver does; so exhaustive coverage carries over (`Refining.bridge_complete`). `q` with `x ≥ 1` covers exactly `{1, 2}` (`t11_covers`); a free `x` with `x = y + 1` covers exactly the positive numbers (`t10_covers`), as R1's `positive` does by binding.

All theorems depend on at most `propext` and `Quot.sound`.

## 1. Status

| Criterion | Status |
| --- | --- |
| `lake build --wfail` and every check pass | Met |
| T0–T13, axioms pinned | Met, except T2's stretch (`2x − 2y = 1` needs a divisibility certificate: not built) |
| DESIGN D12–D15, Q8 updated; TRACE §20 | Met |
| `doc/REVIEW-D23-25.md` | Written; open for Tim |

| Test | Theorem | Axioms |
| --- | --- | --- |
| T0 | `eval_add`, `eval_scale`; `checkDerive` | at most pQ; ∅ |
| T1–T4 | `checkDerive_sound`, `checkClose_sound`, `split_sound`, `checkModel_sound`; `t1_derives`, `t2_closed`, `t3_cover`, `t4_model` | pQ |
| T5 | `t5_bogus_close`, `t5_bogus_model`, `t5_negative`, `t5_mutant_unsound` | ∅, `propext` |
| T6 | `solve_models_iff`, `solve_all_closed`, `solve_model_sound`; `t6_liar`, `t6_splitter`, `t6_k5` | pQ for the laws; ∅ for the runs |
| T7 | `project_iff`; `t7_law`, `t7_mutant_fails`, `t7_none` | pQ |
| T8 | `dropEntailed_iff`; `t8_law`, `t8_unchecked` | pQ |
| T9 | `coversC_bridge_iff`, `Refining.bridge_complete`, `storeModel_models`, `Refining.witnessed_covers`, `bridge_exhaustive` | pQ |
| T10 | `t10_covers` | pQ |
| T11 | `t11_shown`, `t11_covers` | ∅, pQ |
| T12 | `t12`, `bridge_fuel0` | ∅ |
| T13 | `multiplicity`, `order`, `rounds`, `merge_loses` | ∅, `propext` |

## 2. What was built

* **Model relation and checkers** (`Linear.lean`): linear expressions over `Int` with variables numbered by `Nat`; atoms `p ≤ 0` and `p = 0`; `Models ρ Γ`. A certificate is a list of (atom index, multiplier); multipliers on inequalities must be non-negative. Derivation, closure, split and model validation, each with its law.
* **Checked driver** (`Solver.lean`): `solve` applies a solver's verdict only after its checker accepts it; leaves are closed, a checked model, or unresolved. Projection through a unit-coefficient equality, exact by `project_iff`; entailed-atom removal, preserving models given a checked derivation.
* **Bridge** (`Constrained.lean`): an answer's store is the atoms, `x ≥ 0` per variable, and `x = n` for each variable the answer's map fixes to a numeral (read through `numeral`, sound by `numeral_sound`). Closed answers are dropped, checked models confirm, the rest are kept unresolved and set `undecided`.
* **Exhibits** (`Exhibits.lean`): `0` against `0 <|> 0` has the same coverage and one against two answers; swapped branches reverse the order; value-level merging of two residual answers loses the environment `x = 0`.

## 3. Deviations and findings

1. **Integers, not rationals** (D15, K2): core `Rat` lemmas need `Classical.choice`; ADOPTION's test is over naturals anyway.
2. **`Lin` is not polymorphic in the variable type** (K3): dense coefficient lists over `Nat`-numbered variables; the bridge numbers its variables by a list of IDs.
3. **Correction after review (doc/REVIEW-39-53.md §2): a store model is not a solution.** The bridge first labelled an answer `confirmed` when the solver's model passed the check against the answer's store. The store is a relaxation of the answer's map (it keeps the numerals the map fixes, not the relation between open variables), so `positive` with `x = 0` was labelled confirmed with `undecided` clear, though it has no solution. The theorems were true, but the label misled. Now a store model gives `candidate`, and `witnessed` needs a checked joint witness: the model's numerals are added to the answer's map by checked bindings, the program still has a value under the refined map, and that map fixes every variable to the model's number. `Refining.witnessed_covers` proves that a witnessed answer has a constrained instance; `undecided` is set unless every kept answer is witnessed. Regressions: `positive_x0`, `alias_x0y1` (candidates) and the control `positive_x2y1` with `positive_x2y1_covers` (`Cleap/Tests/Constrained.lean`). Open: compiling the map's Peano relations into the store, so that such candidates are refuted (K12b).
4. **`omega` can pull in `Classical.choice`**: on an `↔` goal, and on one `False` goal from list-length facts. Proving each direction separately, or a direct contradiction, avoids it. `simp` on `if i + 1 = 0` does too; use `if_neg (Nat.succ_ne_zero i)`.
5. **An unresolved answer may have no constrained instance**: `undecided` marks it, and coverage (`CoversC`) asks for an instance, so the coverage theorems hold regardless; but such an answer must not be used to claim presence.

## 4. Next

* Tim decides `doc/REVIEW-D23-25.md`; then C2 (capsules).
* C3 (atoms inside the search: `Constraint.atom` and the search node) needs its own design debate.
* Small follow-ups: divisibility closure (T2 stretch), compiling the map's alias, zero and successor relations into the store (K12b).
