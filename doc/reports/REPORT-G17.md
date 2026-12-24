# Report: step G17 (projections as values, and unknowns behind a guard)

24 December 2026 · brief: `doc/TASK-G17.md` · design: `doc/DESIGN.md` (not edited) · trace: `doc/trace/G17.md`

**Status: part 1 is done. Part 2 follows in its own pull request.** `(q.2, q.1)` is lifted, has all its generated evidence, and means what the `match` means. Axioms: at most `propext`, `Quot.sound`. No `sorry`.

**Near the root:** `Cleap/Meta/Lift.lean` and `Cleap/Std/Prod*.lean` changed.

## 1. Part 1: a projection of a pair variable

**What it becomes.** `q.1` is lifted to the owner's open projection `Prod.L.fstO q`, and `q.2` to `Prod.L.sndO q`. Both exist since step G8.1. Each is applied to the variable, so two projections read one computation, and a choice in it has one identity (E3). A projection of an expression binds the expression first (E4), and then reads the name.

**The proof against `match` (E1).** `IsField` lists what a lifted `match` does that returns a field, one equation for each form of a pair. `fst_is_match` proves that the open projection then has the same meaning under every valuation. For the generated code the equations hold by `rfl` (`firstM_isField`). They hold from fuel 1 on. At fuel 0 a `match` on a pair that isn't known yet is cut, and a projection has nothing to wait for.

**The generated evidence** (order, bound, typing, goodness, keys, legality) reads projections by one lemma each. A program with projections has the same list of evidence as its `match` form.

**The graphs.** Behind a guard a projection has the graph of its `match` (`low_same`, `one_same`), with soundness, coverage and correctness.

## 2. The tests

| Test | Result |
| --- | --- |
| T1, a choice between two pairs | the two pairs exchanged, two results |
| T2, the second field fails or runs out of fuel | the first field is given, at fuel 0 too |
| T3, `(q.1, q.1)` with a choice in the field | two results |
| T3, the mutant that computes the pair twice | four results. `both_source` proves that the source doesn't derive `(0, 1)`, and `bothTwice_result` that the mutant has it |
| T4, `(q.2, q.1)` where a field fails | no result |
| T5, projection and `match` | same results (proof), same graph (proof) |

## 3. Older records that moved

- `P11Surface.gOut` and `gUnify` were refused and are lifted now. `gNonVar` is refused in new words, which say what to write.
- `A9Tests.twoFaults` used a refused projection as its first fault. It uses one inside an atom now.
- Five older modules (`GuardSupp`, `P23Tests`, `P24Tests`, `U2Tests`, `V10Tests`) have two to four generated proofs more in their pins, and lost none. The monotonicity walk now applies lemmas that it couldn't apply before (`applyWalk`).
- The number of the owner's constants in `ProdDiamond` is 255. It was 247.

No program that was lifted before changed its code, and no recorded graph changed.

## 4. Deviations and choices

- **C1. The general theorem and not the generated source pairing.** The source reader already gives `q.1` its meaning. But the generator that pairs a program with its source term knows numbers only, and no pairs. So the comparison with the `match` is a theorem about every pair, and the graphs use the joint route.
- **C2. The meanings are equal, and the programs aren't.** On an unknown pair the generated `match` lists a second alternative, which fails. No valuation selects it.
- **D1. A projection with no guard and no second name in front** (`let q := free; (q.2, q.1)`) is lifted and has its graph. Its source theorem is refused, because the plain route doesn't know the construct `snd`. The change belongs in the pair-graph generator, so it comes with part 2.
- **D2.** A projection whose result is a function that is applied further (`q.1 x`) stays refused, by name.
