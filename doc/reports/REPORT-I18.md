# Report: step I18 (modules: the interval closer as the first real client)

23 December 2026 · Claude for Timothy Barbour · Brief `doc/TASK-I18.md` · Trace `doc/trace/I18.md`

## 1. Summary

- **`RefSolver`, `IntervalCloser`, `IntervalRefine` and `ExtremalCloser` are Lean modules**, about 1,900 lines, over `Linear` and `Solver`. No `import all`. Among the four, one body is exposed.
- **The interval closer rests on a law.** Its main theorem J1 unfolded the checker and the arithmetic of `Lin`. It now uses `checkClose_iff`: the checker accepts a certificate exactly when its combination is a positive constant.
- **The road was as short as the design's table said.** Four declarations moved down, and the import lines then told the truth.
- **An edit of a hidden body in this chain rebuilds no converted file above it.** This is run on the real files. The legacy clients are rebuilt on every edit, as before (N6).
- On Lean 4.36.0 fewer proofs give a body away than on 4.25.0, so most of I15's private lemmas aren't needed for new code (section 4).

## 2. The cut (I18.1)

`Progress` and `Leaf.modelOf` are now in `Solver`; `atomsWithin` and `models_congr`, with its lemma `dot_congr`, in `Linear`. Names are unchanged. `RefSolver` imports `Solver` only.

One client relied on the old import: `LocalDiscovery` uses a lemma of `SolverProgress` and got it through `RefSolver`. It now names it.

What an edit rebuilds, by the import graph (`scripts/rebuild-sets.py`, modules of the whole tree):

| Edit of | Before (of 738) | After (of 740) |
| --- | --- | --- |
| `Search` | 638 | 634 |
| `Completeness` | 604 | 600 |
| `Linear` | 576 | 578 |

So four files fewer after an edit of the search, and the two new test files more after an edit of the arithmetic. **This is a gain in what the files say, not in time.** A line in `scripts/import-bounds.txt` keeps the closers from importing the search again.

## 3. The laws (I18.2 to I18.4)

| Law | In | In place of |
| --- | --- | --- |
| `checkClose_iff`, over the relation `CombVal` (what a combination is worth) | `Linear` | J1 unfolding `checkClose`, `combine`, `Lin.add`, `Lin.scale` |
| `split₁_eq`, `split₂_eq`, `checkModel_iff`, `atomsWithin_iff` | `Linear` | Clients unfolding those four |
| `refSolver_eq`, `refSolverC_close_of`, `refSolverC_boxStep_of`, `boxStep_unknown_of_lt` | `RefSolver` | The closers' proofs unfolding the solver and the box step |
| `upperOf_of_single_one` and five like it, `storeWidth_cons`, `length_le_storeWidth`, `single_lt` | `RefSolver` | Clients unfolding the bounds of a store |
| `upperB_eq_some_iff`, `lowerB_eq_some_iff`, `pairOf_eq_some_iff`, `pairOf_of_intervalCloser` | `IntervalCloser` | The refinement and extremal files unfolding the readers |

`upperB_spec` and `lowerB_spec` are restated: they give the multiplier's legality and one equation, and no longer mention coefficient lists. `combine_cons`, `dot_zero_env` and `all_zero_of_dot`, public before, are steps of proofs in `Linear` now, and private. No other file used them.

**Exposed bodies.** Three are new, each with its reason in its file:

| Body | Consumer |
| --- | --- |
| `Progress`, `Leaf.modelOf` (`Solver`) | Proofs in `RefSolver` and above take them apart |
| `Crossing` (`IntervalRefine`) | `ExtremalCloser` and the test client build one and take one apart; it is the meaning of A1 and A4 |

`StepRef`, `LeafRef` and `RefProgress` are hidden although a client may one day want them: no module unfolds them now.

**What an exposed body costs.** An edit of one rebuilds every module above it, as before the conversion. For `Leaf.isUnresolved` in `Solver` that is the four files and both clients; for a hidden body it is the file itself. The statement of a law costs the same as an exposed body, but `checkClose_iff` states what the checker means and doesn't change when the checker is written differently.

## 4. What Lean 4.36.0 does

- **What gives a body away.** `simp [f]`, `simp only [f]`, `fun_cases`, and `unfold f` for a recursive `f` still write `f`'s equation to the public file. `unfold f`, `delta f` and `dsimp only [f]` don't when `f` isn't recursive. So here a proof says `dsimp only [f]`, and only the recursive functions have a private lemma (N5). I15's lemmas in `Linear` and `Solver` stay as they are.
- **A client that runs the code is rebuilt when the code changes,** though it can't see the body (N4's third question). `Cleap/Tests/I18Run.lean` shows it: it says `meta import`, and an edit of a hidden body rebuilds it and not `I18Client`.
- A public theorem about a hidden body can't be the bare term `rfl`; `by rfl` is accepted.
- The leak check of I15 blamed a module for stating the exposed body of another one. It now looks up whether the definition is shown where it is defined, or in `Init`.

## 5. Tests

- **T1:** `Cleap/Tests/I18Client.lean`. By laws alone it refutes a store, shows either closer sound, and builds a certificate of its own. Five requests for hidden things fail, and the pinned messages say why.
- **T2:** `scripts/module_chain.py`, six edits of the real files, each compared with a clean build:

| Edit | Rebuilt, of ten modules |
| --- | --- |
| A hidden checker body in `Linear`, the same code | `Linear` |
| A hidden body in `Linear`, `RefSolver` or `ExtremalCloser`, other code | Its own file, and `I18Run` |
| An exposed body in `Solver` | Every module above `Solver` |
| The statement of `checkClose_iff` | Every module above `Linear` |

- **T3:** compared with main's CI run at `8b9a014930`. The coverage counts are the same line for line (5,895 declarations, 21,599 proofs, 73 types, 521 pin files), and so are the audit's verdict and its 249 library modules. The inventory has two modules more, the two test files. The axiom pins of the four files are unchanged. The audit reads 32,650 declarations where it read 32,676. In the nine runtime files that this step changed, the names that went are lemmas that Lean makes for itself (equations, matchers) and one of its recursion helpers.
- **T4:** section 2.

## 6. The next destination (I18.5)

`lake env lean --run scripts/closures.lean` prints this table for all files of `KicsLean`; here are the roots of the runtime and the candidates. *Reaches* counts the files whose constants a file uses. *Unfolded* counts the definitions that some file above names in a `simp`, `rw` or `unfold`: each needs a law or `@[expose]`. It is read from the text, so it is a guide.

| File | Lines | Reaches | Not modules yet | Unfolded above |
| --- | --- | --- | --- | --- |
| `Printing` | 83 | 0 | 0 (0 lines) | 0 of 6 |
| `Core` | 340 | 1 | 1 (83 lines: Printing) | 6 of 19 |
| `Rigid` | 244 | 1 | 1 (340 lines: Core) | 9 of 21 |
| `Lifted` | 465 | 1 | 1 (340 lines: Core) | 32 of 41 |
| `Order` | 153 | 1 | 1 (340 lines: Core) | 0 of 0 |
| `Search` | 639 | 3 | 2 (493 lines: Core, Order) | 43 of 50 |
| `Meaning` | 412 | 4 | 2 (979 lines: Core, Search) | 27 of 36 |
| `Levels` | 235 | 2 | 2 (979 lines: Core, Search) | 4 of 8 |
| `Fair` | 111 | 3 | 3 (1132 lines: Core, Order, Search) | 4 of 8 |
| `Equality` | 807 | 5 | 3 (1217 lines: Core, Lifted, Meaning) | 1 of 5 |
| `WellScoped` | 255 | 4 | 3 (1391 lines: Core, Search, Meaning) | 2 of 12 |
| `Invariants` | 296 | 4 | 4 (1646 lines: Core, Search, WellScoped, Meaning) | 0 of 2 |
| `Negation` | 494 | 4 | 4 (1728 lines: Core, SortedModel, Meaning, Sorts) | 0 of 19 |
| `Unification` | 1130 | 8 | 7 (2587 lines) | 0 of 11 |
| `Proofs` | 1018 | 9 | 8 (3061 lines) | 0 of 13 |
| `AtomTheory` | 307 | 12 | 8 (4570 lines) | 10 of 14 |
| `Constrained` | 644 | 17 | 13 (6474 lines) | 7 of 20 |
| `ExactStore` | 856 | 19 | 15 (8459 lines) | 8 of 16 |

**What the table says.** There is no second short road. Of the 107 files, 96 use `Core`, 80 `Search` and 81 `Meaning`, the last two with bodies that the files above unfold: 43 of 50 and 27 of 36. Converted as they are, those two would expose almost everything, which is a header without hiding.

**What I would choose: `Equality`,** 807 lines of which one definition in five is unfolded above. It needs `Printing`, `Core`, `Order`, `Search`, `Lifted` and `Meaning` first, about 2,100 lines. `Unification` is larger, and no file above it unfolds any of its definitions; it needs those six, `Equality`, and also `WellScoped`, `Invariants` and `Agreement`, which hide nearly all of theirs. I would take it in this order:

1. `Printing` and `Core` alone: 423 lines, six exposed bodies at most.
2. Laws for `Search`, before any header: which of the 43 bodies do clients need as computation, and which only for a fact? If most need the computation, stop there and leave `Search` legacy.

## 7. Differences from the brief

- `dot_congr` moved with `models_congr`, whose proof is its only use in the runtime.
- `scripts/public-file.lean` and the check texts changed, for the false alarm in section 4.
- The axiom pins of the four files moved into legacy test files, since a module may not print axioms. Their contents are unchanged.
