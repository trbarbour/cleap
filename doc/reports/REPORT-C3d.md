# Report: step C3d (the `atom!` surface and its source rule)

16 December 2026 · plan: Fable's design review after step C3c (there is no TASK brief; this report records the plan) · design: `doc/DESIGN.md` D37, D10, L14, L17, L23 · code: `KicsLean/AtomGuard.lean` (new), `Cleap/Placeholders.lean`, `Cleap/Meta/Surface.lean`, `Cleap/Meta/Lift.lean`, `Cleap/Meta/Evidence.lean`, `Cleap/Meta/Goodness.lean`; part 2: `Cleap/Source/Syntax.lean`, `Semantics.lean`, `Renaming.lean`, `Cleap/Bridge/Extract.lean` · tests: `Cleap/Tests/AtomSurface.lean`, `Cleap/Bridge/AtomPaired.lean` (new) · trace: `doc/TRACE.md` §34

> **Linear atoms can be written in logic code.** `atom!(x + 2 * y ≤ 5)` inside a `@[logic]` definition lifts to one atom guard, which the pruned search (step C3b), its rounds and its parallel rounds (step C3c) post, prune with and check at the leaf. Under the joint meaning the atom gives `true` exactly when every operand has a value and the relation holds, and never gives `false` (`linAtom_semA`).

Every theorem depends on at most `propext` and `Quot.sound`, and the axioms are pinned. Part 1 (target and surface) is PR 72; part 2 (source rule and bridge) follows it.

## 1. Plan and status

Part 1, in Fable's stop order.

| Item | Theorem or test | Axioms |
| --- | --- | --- |
| The meaning of an atom | `linAtom_semA`, `linAtom_ne_false` | pQ |
| Evidence for the generator | `linAtom_good` (propext), `linAtom_typed`, `linAtom_mono` (none) | |
| Surface, macro, lifter | `atom!` in `Logic.Surface`; `Logic.atom` in `Lift.lean` | |
| Validation cases | `Cleap/Tests/AtomSurface.lean` | |
| `twoGuards_exact` as a theorem for all valuations | `two_exact_all` (`Cleap/Bridge/AtomPaired.lean`, tagged by branch and `x`); the grid check `two_exact` stays as a regression | pQ |

pQ = `[propext, Quot.sound]`.

## 2. What was built

- **Grammar.** `atom!(lhs rel rhs)`, `rel` one of `≤ < ≥ > =`; a side is `t₁ + … + tₙ`, each a numeral, an operand (any `term:max`) or `numeral * operand`. The numerals, `+`, `*` and the relation are tokens: no `LE`, `HAdd` or `OfNat` instance of the operands' type is consulted (`rev_same`). Scoped in `Logic.Surface`, as `=:=`.
- **Normalisation.** The macro writes `lhs - rhs ≤ 0` (`<` adds one to the constant; `≥` and `>` swap the sides) or `lhs - rhs = 0`, keeps operands in written order and merges nothing. The placeholder is `Logic.atom (r : Logic.Rel) (l : Logic.Lin α) : Bool`.
- **Runtime.** `N.L.linK` reads an operand by its spine: `zero` ends, `succ` adds the coefficient to the constant, a hole contributes the term `(i, c)`; choices are pull-tabbed and guards hoisted, as `=:=` does. Holes are never narrowed, so no fuel is needed. `linAtom` always ends in one guard `guard g (atom ⟨terms, const, rel⟩) true`, with `g` the call site's ID.
- **Lifter.** The operands' type must be connected with a Peano shape (its reference is `KicsLean.N.L`); each operand crosses by `toRef`, the result by the `Bool` connection's `ofRef`. The generator's evidence (`X.R`, monotonicity and goodness) is produced for definitions with `atom!`, and the audit finds the generated declarations structural and axiom-free. Two gaps found by Codex review are closed: the supply analysis now counts `Logic.atom` as demanding an ID (a helper whose only such operation is an atom was refused), and the evidence walkers have congruence lemmas for an atom over parameters (`linAtom_le`, `linAtom_sw`, with the literal operand list taken apart by `OpsLe` and `OpsGoodS`). Before, such a helper silently had no evidence, since with a `free` operand both sides of the monotonicity goal are equal and reflexivity closed it.

## 3. Tests (the validation cases)

| Case | Rows |
| --- | --- |
| Shared operand: both atoms name `x`; answers exactly 1 and 2; a shared atom is posted once | `between_row`, `between_exact`, `shared_row` |
| Repeated coefficient: two terms kept in the payload; answers exactly 0 and 1 | `rep1_row`, `rep1_exact`, `rep2_row`, `rep2_exact` |
| Nonstandard comparison instance: same lifted term under a reversed `LE N`; a plain `decide (x ≤ 0)` is refused | `rev_same`, `plainLe` (pinned message) |
| Invalid sort: a `Bool` operand refused at compile time; a non-numeral coefficient refused by the macro | `badSort`, `badCoef` (pinned messages) |
| Private child: a `match`-bound predecessor is `arg 0 x` (answers exactly 2); `x = 2 * y` keeps `y` (answers exactly the evens); an atom on a dead child is refused | `pred_row`, `pred_exact`, `evens_row`, `evens_exact`, `dead_row` |
| Astra's two branches: answers exactly 0 and 3, never 1 or 2; the same under rounds and parallel rounds | `two_row`, `two_exact`, `two_rounds`, `two_par` |
| Atoms over parameters: an atom-only helper is lifted with a supply; helpers and a query calling one get monotonicity and goodness evidence | `bounded_row`, `bounded_exact`, pinned `#logic_evidence` for `bounded`, `check`, `twoOps`, `useBounded` |
| `>` and `≥` | `gt_row` |

"Exactly" is checked against `semA` on a grid of valuations (values below 6 or 7), not proved for all valuations.

## 3b. Part 2: the source rule and the bridge

| Item | Theorem or test | Axioms |
| --- | --- | --- |
| Source syntax: `Rel` (`le`, `eq`) and `Tm.atom rel [(c, x), …] k : Tm Γ .bit`, operands variables of sort `nat` | `Cleap/Source/Syntax.lean` (rename; substitution never meets an atom) | |
| Truth rule: `atom` derives `one` when every operand has a number (`Val.num?`, structural) and the relation holds of `Σ c · n + k`; nothing else | `Derives.atom`, `Derives.atom_iff` (none), `Derives.atom_one_iff` (propext); monotone and renaming-invariant | |
| `source%` reads `atom!` over let-bound variables; any other operand is refused | `x1_two` (`rfl`); `nonVar` (pinned message) | none |
| The joint denotation | `answersA S P v := ∃ n σ, Coherent σ ∧ Sorted S σ ∧ semA σ (P n root) = value v`; `ensureL_semA`, `linAtom_holeFree` | none |
| The joint pairing statement | `SourceLevelA S e enc P := ∀ b, Obs e (enc b) ↔ answersA S P b` | |
| Astra's two branches paired | `two_obs` (source: exactly 0 and 3), `two_answersA` (program: exactly 0 and 3), `two_paired` | pQ |
| Mutant: first relation flipped | `flipped_unpaired` (it answers 1, which the source excludes) | pQ |

The two truth rules, `linVal` with `Rel.test` in the source and `LinAtom.truth` in the runtime, are written independently and meet only in `two_paired`. `SourceLevel` (over `answers`) is unchanged; `SourceLevelA` stands beside it, as `answersA` beside `answers`. As planned, the sort context is supplied by hand (`ctxTwo`) and the program is run through `toRef`.

## 4. Proposals for `doc/DESIGN.md`

Not edited here.

- **D37 addendum.** The grammar above; an atom derives success only; operands are read by spine, never narrowed; guards are always emitted; source atoms range over variables (part 2).
- **L4/D12.** With atoms, the denotation is the joint meaning (`answersA`, part 2); `sem` and `answers` stay the binding-only approximation, bridged by `sem_semA`. `semA` is not merged into `sem` (Fable, C3c review).
- **D32/L15.** Restate capability `source` over the joint meaning when `statementOf` is next revised.
- **Open (P1).** Generated `BranchTerm` and `SortedTerm` instances and sort contexts: tests run generated programs through `toRef` with a hand-supplied sort context. `answers` should itself require `Sorted` (L14).
- **D9/D16.** Subtraction and integer operands wait for native numbers.

## 5. Open

- A general theorem that `source%` of any `atom!` program is paired (here one program and one mutant, by hand), and `answersA` with a generated sort context (P1).
