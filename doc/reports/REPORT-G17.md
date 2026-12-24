# Report: step G17 (projections as values, and unknowns behind a guard)

24 December 2026 · brief: `doc/TASK-G17.md` · design: `doc/DESIGN.md` (not edited) · trace: `doc/trace/G17.md`

**Status: both parts are done, in two pull requests (part 1 is PR 407).** `(q.2, q.1)` is lifted, has all its generated evidence, and means what the `match` means. `atom!(p.1 ≤ 2) &> (let x := free; atom!(x ≤ p.1) &> (x, p.2))` has its graph, its claims, soundness and coverage. Axioms: at most `propext`, `Quot.sound`. No `sorry`.

**Near the root:** part 1 changed `Cleap/Meta/Lift.lean` and `Cleap/Std/Prod*.lean`. Part 2 changed `Cleap/Meta/PairEnvEmit.lean`, `Cleap/Bridge/G16Guards.lean`, `GraphTele.lean` and `GraphGen.lean`.

## 1. Part 1: a projection of a pair variable

**What it becomes.** `q.1` is lifted to the owner's open projection `Prod.L.fstO q`, and `q.2` to `Prod.L.sndO q`. Both exist since step G8.1. Each is applied to the variable, so two projections read one computation, and a choice in it has one identity (E3). A projection of an expression binds the expression first (E4), and then reads the name.

**The proof against `match` (E1).** `IsField` lists what a lifted `match` does that returns a field, one equation for each form of a pair. `fst_is_match` proves that the open projection then has the same meaning under every valuation. For the generated code the equations hold by `rfl` (`firstM_isField`). They hold from fuel 1 on. At fuel 0 a `match` on a pair that isn't known yet is cut, and a projection has nothing to wait for.

**The generated evidence** (order, bound, typing, goodness, keys, legality) reads projections by one lemma each. A program with projections has the same list of evidence as its `match` form.

**The graphs.** Behind a guard a projection has the graph of its `match` (`low_same`, `one_same`), with soundness, coverage and correctness.

## 2. Part 2: an unknown bound behind a guard

**Why step G16's readers didn't serve it.** Their completeness keeps the valuation. But the source chooses the value of an inner unknown after the condition, and that value has to be put on the unknown's root. So the valuation changes.

**What is kept instead (E6).** `RCX X` says that a reader keeps the roots `X` in scope in front of it (`Cleap/Bridge/G17Unknown.lean`). There is one rule for each thing that is taken off the term:

- `RCX.unknown` takes off an unknown. Its root must not be in `X`, and must have a type. Behind it the root is in scope.
- `RCX.guard` takes off a guard. Its atom must read roots of `X` only. So its condition stays true when an unknown behind it gets a value.
- `RCX.name` takes off a second name, as before.

`decide` checks each premise. The proof is about the layered program (E7). That the order of the two is harmless is what `RCX.guard` proves, and nothing is moved.

**The layers (E8).** The list of step G16 has one more kind, `Layer.unknown`. There is no second list, and no rule by a count. The unknown keeps the supply that it had.

**Coverage.** The graph's coverage needs a valuation that agrees on the public inputs only. `graphCovers_of_tele_agree` says so. The older rule and the new one, `graphCovers_of_tele_scoped`, are its cases.

**The readable graph.** An inner unknown is quantified where it stands: `∃ p₁ p₂, p₁ ≤ 2 ∧ ∃ x, x ≤ p₁ ∧ v = (x, p₂)`. The query route for numbers uses the same reader.

**Projections with no guard in front** have their source theorem now (T5, `sw` and `one`), and so has a successor of a projection, `(succ q.1, …)`.

## 3. Which statement tells the two places apart (T7)

`inResult` binds an unknown between its guards. `inFront` binds it before them.

- The graphs are the same relation (`places_same_graph`).
- The key equation doesn't tell either. A binding runs nothing, so the list of layers with the unknown in front is an equation of the same program (`places_same_program`).
- **The source theorem tells.** Its term has the binding behind the guard, and the two terms are different (`places_apart`).

## 4. The tests

| Test | Result |
| --- | --- |
| T1, a choice between two pairs | the two pairs exchanged, two results |
| T2, the second field fails or runs out of fuel | the first field is given, at fuel 0 too |
| T3, `(q.1, q.1)` with a choice in the field | two results |
| T3, the mutant that computes the pair twice | four results. `both_source` proves that the source doesn't derive `(0, 1)`, and `bothTwice_result` that the mutant has it |
| T4, `(q.2, q.1)` where a field fails | no result |
| T5, projection and `match` | same results (proof), same graph (proof) |
| T6, behind a guard that fails | no result (`fails_none`). A search that the fuel cuts stands behind it, and the program means a failure and not a cut (`failsSlow_semA`) |
| T6, behind two guards, and between them | served (`behindTwo`, `between`) |
| T6, with the name of an outer unknown | another unknown: no result of `shadow` has equal fields (`shadow_apart`) |
| T7 | section 3 |
| T8 | section 5 |

## 5. The scan (T8)

The scan of step G14 again, over every program whose result is a pair. What part 2 changed for the older ones:

- Newly served: `G16Demand.innerFree` and `V14Tests.k2`, which were refused for "a private unknown in the result beside an atom guard". No program of the repository is refused for that any more.
- Lost: none.

Of the queries for numbers, `NEG4Tests.guarded` now has its readable graph, `1 ≤ x ∧ ∃ y, v = y`.
## 6. The tests of the review (T9 to T12)

They are in `Cleap/Bridge/G17Review.lean`, on part 1, part 2 and step A12 together. None of them shows a fault.

| Test | Result |
| --- | --- |
| T9, `(q.2, q.1)` with nothing in front | its source theorem, graph and claims (`G17Behind.sw`), by the joint route |
| T9, a choice between two pairs | two results, also through a second name (`together`) |
| T9, a choice in a field that nobody reads | the program is the numeral at every fuel and supply (`unread_value`) |
| T10, guards that fail | the meaning is a failure while what stands behind is cut (`failsSlow_semA`). A search that lets a guard use the solver visits two nodes at every round, and never the unknown (`closed`). Where the guards hold it goes on (`opened`) |
| T10, an unknown used twice | one root in the layers (`holds_layers`), and equal fields in every result (`holds_same`). With an unknown for each use there is a result `(0, 1)` (`holdsTwice_other`) |
| T11, fuel 0 | the projection has a result where the match is cut (`zero_differs`), so `IsField` fails there (`firstM_not_isField`) |
| T11, from fuel 1 on | equal results (`first_same`). But the match lists a second alternative, which fails (`second_fails`), and the projection lists none that fails (`no_second`) |
| T12, code, supply and choices | the same code as with the variable written, for a call at the outer and at the inner name (`turn`, `under`) |
| T12, meaning | the source terms are equal (`level_same_source`), and every graph is read off them |
| T12, `(id n) \|> fun k => f k` | refused, also beside a projection (`computed`) |

**What T12 doesn't have** is a generated graph to compare. `#logic_graph` reads a recursion only when its step is built from number constructors, and a step with a projection isn't. This is so for the program with the variable written too.

**A finding outside this step.** The solver refutes a store by two atoms that bound one unknown. A guard over numbers alone, such as `1 ≤ 0`, is no such pair. So the search keeps its result as undecided, and goes on behind it. This is so in a program with no unknown at all (`noUnknown`: `let c := 0; atom!(1 ≤ c) &> (c, c)`). No wrong result comes of it, since the result is marked. **Proposal P1:** let the solver close a store with one atom that is false and has no unknown.

## 7. Older records that moved

- `P11Surface.gOut` and `gUnify` were refused and are lifted now. `gNonVar` is refused in new words, which say what to write.
- `A9Tests.twoFaults` used a refused projection as its first fault. It uses one inside an atom now.
- Five older modules (`GuardSupp`, `P23Tests`, `P24Tests`, `U2Tests`, `V10Tests`) have two to four generated proofs more in their pins, and lost none. The monotonicity walk now applies lemmas that it couldn't apply before (`applyWalk`).
- The number of the owner's constants in `ProdDiamond` is 255. It was 247.
- With part 2, `G16Demand.innerFree`, `V14Tests.k2` and `NEG4Tests.guarded` record what is served in place of a refusal.

No program that was lifted before changed its code, and no recorded graph changed.

## 8. Deviations and choices

- **C1. The general theorem and not the generated source pairing.** The source reader already gives `q.1` its meaning. But the generator that pairs a program with its source term knows numbers only, and no pairs. So the comparison with the `match` is a theorem about every pair, and the graphs use the joint route.
- **C2. The meanings are equal, and the programs aren't.** On an unknown pair the generated `match` lists a second alternative, which fails. No valuation selects it.
- **C3. An inner unknown's number has a name of the reader's own** (`x`, `y`, … or `x₁ x₂`), and not the user's. It is chosen apart from every name in scope.
- **C4. Of several unknowns behind one guard** the list of layers has them first, and then the openings behind that guard. The source theorem has the exact order.
- **D1.** A projection whose result is a function that is applied further (`q.1 x`) stays refused, by name.
