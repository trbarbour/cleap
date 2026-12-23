# Report: step G16 (several guards before a pair)

23 December 2026 · brief: `doc/TASK-G16.md` · design: `doc/DESIGN.md` D34, D41 (not edited) · trace: `doc/trace/G16.md`

**Status: all four parts done, in one pull request.** `atom!(p.1 = p.2) &> atom!(1 ≤ p.1) &> p` has its graph, its claims, soundness and coverage. Five older programs that were refused are served now, and none lost its graph. Axioms: at most `propext`, `Quot.sound`. No `sorry`.

**Near the root:** `Cleap/Meta/PairEnvEmit.lean` changed. It is third of the changes that rebuild much (A11, V26, G16, I20). It is built on `main` with A11 and V26.

## 1. Which rule of E1

**The first choice: a rule that takes the guards one at a time.** A program is a list of *layers* around its result. A layer is a guard with its identity and its atom, or the opening of a pair. One guard is the list of one. There is no rule for two, and none by a count.

- **The program's side.** `semA_below` (`Cleap/Bridge/G16Guards.lean`) says that the value of a layered program is its result's value and the conjunction of its atoms. It takes one layer in each step. Its premise about openings is decidable, and `decide` checks it.
- **The source's side.** `RS.guard` and `RC.guard` take one guard from a source term and leave a reader of what is behind it, in the same form. `RS.name` and `RC.name` do the same for a `let` between guards.
- **The key equation (E3, E4).** For several layers, `q.guard_shape` states the program as `below [layers] result`: each guard with its own identity, and each opening where it stands.

## 2. The parts

- **A constant beside a pair's field (G16.1, E5).** Literals and `let`-bound constants, in both orders, with successors on either side: `atom!(p.1 ≤ 2) &> p` has the graph `∃ p₁ p₂, p₁ ≤ 2 ∧ v = (p₁, p₂)`. An atom over constants is evaluated where it stands. If it is false, the graph has no results (`falseBeside_none`, `constLast_none`).
- **Several atoms (G16.2).** `gEq` has the graph of T1. `gEq8` has three conditions, and `gEq8_none` proves that it has no results. Two equal atoms are two guards and one condition (`twin_iff`). A public number may occur in the second guard only (`pub`).
- **What a guard hides (E2).** `semA_hidden` says that a guard whose atom is false has the value of a failure, whatever is behind it. `hidden` says the same of the source. T3 checks it on a failing operand, and on an operand that the fuel cuts. In the control, `showsFuel`, the same operand stands in front, and the program is cut there.
- **A second name (G16.3, E6).** It is resolved through the environment's position to the binder, and to the field if a field was named. The printed name isn't used: `shadow` has an inner binder with the outer one's name, and `shadow_iff` proves which pair each guard reads.
- **A `match` after the guards (G16.4, E7).** The match isn't moved. The equation says which guard it is behind, and at fuel 0 the program is cut there and not above the guard (`same1_cut`). `pair_chosen` proves that a well-typed valuation gives the pair's root its one constructor. That covers both cases: a pair that a guard has read, and one that nothing has read.

## 3. The mutants (T2)

| Mutant | Result |
| --- | --- |
| the second guard dropped | refused by the key equation |
| the second guard given the first's identity | refused by the key equation |
| the two atoms exchanged, identities kept | also refused by the key equation |

The third would say nothing false of the results: `meaning_swap` proves that the graph is the same. Only the equation tells the two programs apart.

## 4. The scan of step G14, and the table of step G12, made again

**The table is unchanged:** 37 complete kinds of 40. The three others are a real choice before a pair with a guard, and a binding that always fails, with and without a guard.

**Served now, five:** `P11Surface.gEq`, `P11Surface.gEq8`, `G8Privs.dep` (an operand that a deterministic binding names, beside a pair's field), `G15Pairs.twice` (one pair by two names in one atom), `G15Pairs.after` (a match after the guard).

**“A second guard” that remains, three:** `P11Alias.m6`, `m7`, `m8`. The construct is `a =:= b` behind the first guard. It is the only one, and the refusal names it.

**Refused still, for other reasons,** as in the report of step G15: a real choice before the pair, an atom over two pairs, a field that changes with fuel, a guard inside a field (`P12Tests.t2Call`), no pair left, and the unknown pair itself as the result. This step's own tests of refusals are left out.

**No older program lost its graph, and no recorded graph changed** (criterion 1). The older records that moved are three refusals that became graphs or source theorems, three refusals with new words, and one line that names the theorem used.

## 5. Time

| `lake env lean Cleap/Bridge/G15Pairs.lean`, same machine | seconds |
| --- | --- |
| before | 36.4 |
| after | 33.6 |

One run each, so the difference is within what runs vary by. The file is the slowest of the generated graphs. It has two more source theorems now. The new `G16Several.lean`, with 16 programs of its own, takes 19 s.

## 6. Deviations and choices

- **C1. One guard keeps its own lemma.** The rule for lists covers it. But three older tests compare a generated proof with one written by hand, by the library lemmas used, and a new route would have changed what they compare. So a program with one guard and no other layer is proved as before. The reader of its atom is also the older one, for the atoms that it could read.
- **C2. The statement of `guard_shape` is unchanged for one guard,** also below a pair that is opened first. The list form is used for the rest.
- **C3. An opening may be *forced*.** If the result doesn't depend on the match, the lifted choice has the same body in every alternative. The layer then says so, since the equation wouldn't hold otherwise.
- **C4. A `let` of a deterministic number between guards is served.** The brief doesn't ask for it, but a match behind a guard introduces such bindings.
- **C5. Two guards with one identity are refused** before any proof is tried.
- **D1. Files outside the brief's list:** the test options' check, and row CT2 of `doc/CHECKS.md`. `PairEnvKit.lean` needed no change.
- **D2.** `N.succ p.1` can't be written inside `atom!`, and the lifter refuses `p.1` outside an atom operand. The tests bind such numbers by `let`, or by a match. This is a limit of the surface.

## 7. Proposals

- **P1. `=:=` beside a guard.** It is all that is left of “a second guard”. It gives an unknown a value, so it needs its own layer, with a proof of what later guards then read.
- **P2. A private unknown bound behind a guard** (`G16Demand.innerFree`) is refused. `let q := free` after a guard is natural to write.
- **P3. A projection outside an atom** (`(q.2, q.1)`) isn't lifted. Users will meet this before the limits above.
