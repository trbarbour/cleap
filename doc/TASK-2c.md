# Task brief: KiCS2-for-Lean prototype, step 2c (valuation semantics, unification, exhaustiveness)

14 December 2026 · Timothy Barbour

## Goal and scope

Put the prototype core on the corrected foundations of `doc/DESIGN.md` (14 December), and prove what step 2b left open. In order:

1. Change the `choice` node to the n-ary form.
2. Define meaning over valuations (`sem`, the new `answers`) and restate soundness.
3. Replace `Reference.Built` by a well-scoped map invariant.
4. Prove the unification specification in its corrected form.
5. Prove per-round completeness and the rest of the exhaustiveness theorem.

Proofs are required on `N.L` and `Bool.L` only. `List.L` and `Pair.L` must be migrated and keep their tests, but need no new proofs.

Everything is still hand-written: no macros, no elaborators, no `MetaM`. A parallel task (`doc/TASK-3x.md`) works in a separate directory; don't touch `Experiments/`. Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it.

**If time runs out, stop in the order above.** Each part is useful without the later ones. Report exactly what is proved, what is stated, and what is missing.

## Inputs

- **Design:** `doc/DESIGN.md`. Relevant: Meaning (valuations, soundness in two parts, exhaustiveness), Lifted types (n-ary `choice`, constraints, well-scoped maps, the specification), Search, D2, D4, D10, D12, D23, Q14.
- **Earlier work:** `doc/reports/REPORT-2.md` (findings 1–9), `doc/TASK-2.md` (C1–C7 hold unless changed below), the code in `KicsLean/`.
- **Lean:** 4.25.0, core only. `lake build --wfail`, `lake test`, `scripts/check-forbidden.sh` and `scripts/test-checks.sh` must keep passing.

## Why the step 2b statements must change

A review of step 2b ran these against the merged code:

- `[].addBinds [(0::x, ctor 0 0)]` succeeds, so a `Reference.Built` map can hold an entry below an undecided ID.
- `[(0::x, ctor 0 0), (x, alias y), (y, ctor 1 1), (0::y, ctor 1 1), (0::0::y, ctor 0 0)]` is accepted by `addBinds`. It says x's argument is zero and x = y = 2: no finite-term solution.
- `[(x, alias (0::x))]` is accepted: a variable aliased to its own argument hole.
- `Reference.UnifySpec` is false: with `D = [(0::x, ctor 0 0)]`, `a = hole x`, `b = succ (succ zero)`, `D` is `Built` and `D.addBinds (bindsOf a b)` fails, yet a solution exists in `UnifySpec`'s sense.

None of these maps can come from a lifted program, because unification binds a parent before its arguments. But `Built` admits them, so neither theorem U nor theorem E should be stated over `Built`.

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| G1 | Choice node | `choice (i : ID) (ars : List Nat) (alts : Nat → α)`. Branch `k` is valid for `k < ars.length`; `ars[k]` is its constructor's arity. A program choice has `ars = [0, 0]`. `Arities` and the `Susp` fields on `choice` go. `Decision` is unchanged (`ctor index arity`, `alias`). `need i ars` gives the search `ars.length` children. The approximation order compares `alts` pointwise for every `k`. |
| G2 | Narrowing | Narrowing a hole lists one branch per constructor of its type. `Pair.L` gets a `narrow` with one branch (replacing finding 9's guard trick). |
| G3 | Ground terms | `GTerm := app (k : Nat) (args : List GTerm)`, untyped. A valuation is `σ : ID → GTerm`. It is coherent when, for every `i`, if `σ i = app k args` then `args[t] = σ (i.child t)` (written `t :: i` below) for every `t < args.length`. A choice ID takes a value `app k []`. |
| G4 | `sem` | `sem σ : α → Sem β` per lifted type, with `Sem β := value (v : β) \| fail \| cut` and `β` the plain type of ground values (the type theorem A embeds from; define one per lifted type where none exists yet). It is structural on the term and takes no fuel: `choice i ars alts` follows branch `k` only when `σ i = app k args` with `k < ars.length` and `args.length = ars[k]`, and fails otherwise (so a valuation that selects a branch always satisfies the decision the search records for it, `ctor k ars[k]`); `hole i` decodes `σ i` (an ill-typed term fails); `guard g (bind bs) x` checks `bs` against `σ` and fails if it doesn't hold; `cut` is `cut`. |
| G5 | Satisfaction | `σ ⊨ (i, ctor k a)` when `σ i` has constructor `k` with `a` arguments. `σ ⊨ (i, alias j)` when `σ i = σ j`. `σ ⊨ D` when it satisfies every entry. |
| G6 | `answers` | `answers P v` holds when there are `n` and a coherent `σ` with `sem σ (P n s₀) = value v`. The old map-based definition is removed. Keep the cyclic-map counterexample as a theorem about `eval`, to record why. |
| G7 | Instances | An answer `(a, D)` denotes `a[σ]` for the coherent `σ ⊨ D`, where `a[σ]` is the `v` with `sem σ a = value v` (a normalised answer has only constructors and open holes; an ill-typed `σ` gives no instance). `Contained` and canonical IDs leave the theorem statements. |
| G8 | Well-scoped maps | Define `WellScoped D` as a `Prop`, with a decidable checker `wellScoped : DecisionMap → Bool` proved equivalent (or at least sound). It requires: no entry at or below an aliased ID other than the alias itself; an entry at `t :: i` only when `i` is decided with arity above `t`; no cycles. Refine the exact form as the proofs need, but it must reject the three maps above and accept every map the search builds in the tests. |
| G9 | Well-scoped bindings | A binding list is well-scoped for `D` when each binding targets a root variable or an argument of a variable that `D` or an earlier binding in the list decides. Prove, for the `N.L` and `Bool.L` unifiers, that they emit such lists (parent first). |
| G10 | Terms and argument holes (Q14) | Statements relating `eval D` and `sem σ` take a hypothesis that the term refers to `t :: i` only under a decision of `i` with arity above `t`. Formulate it, and prove that narrowing and resolution preserve it. Report whether changing how aliases reach descendants would be simpler. |
| G11 | Stopping rule | `Refining.search` stops at the first round with no narrowing cut and nothing undecided, with a constant node budget per round (design D23). `Refining.searchAt_stable` already justifies this. |

## Theorems

All without `sorry`; axioms at most `propext`, `Quot.sound`, `Classical.choice`. A theorem this brief allows to be left "stated" is a `def … : Prop`, used as an explicit hypothesis where later theorems need it. Existing theorems (1–4, A, the search side of E) must keep holding, adapted to G1.

| Id | Statement | Requirement |
| --- | --- | --- |
| S1 | Agreement: if `eval D t = value a`, `σ` is coherent, `σ ⊨ D`, and `t` satisfies G10, then `sem σ t = value a[σ]`. | Required |
| S2 | Soundness, part one: for every `(a, D)` reported by `searchAt` or `search`, and every coherent `σ ⊨ D`, `answers P a[σ]`. | Required |
| W1 | `addBind` preserves `WellScoped` for well-scoped bindings. | Required for `ctor` bindings and for aliasing an undecided variable; the merge of two decided variables may be stated |
| W2 | Under `WellScoped`, `canon`, `resolve`, `occurs` and `addAlias` never run out of their fuel. | Same as W1 |
| W3 | Every map reached by `searchAt` on a program built from the lifted functions is well-scoped. | Required for `N.L` programs; at least checked by `wellScoped` on every answer map in the tests |
| U1 | For well-scoped `D` and well-scoped `bs`: `D.addBinds bs = some D'` for some `D'` exactly when some coherent `σ ⊨ D` satisfies `bs`. | Required for `ctor` and undecided-alias bindings; merge may be stated |
| U2 | Then, for coherent `σ`: `σ ⊨ D'` exactly when `σ ⊨ D` and `σ` satisfies `bs`. | Same as U1 |
| U3 | Every well-scoped map is satisfied by some coherent valuation. | Required |
| S3 | Soundness, part two: every reported answer has an instance. From W3 and U3. | Required if W3 and U3 are done |
| C1 | Per-round completeness: if round `n` is exhaustive, every coherent `σ` and `v` with `sem σ (P n s₀) = value v` have a reported `(a, D)` with `σ ⊨ D` and `v = a[σ]`. Proof route: simulate the search along `σ`; at `need` follow `σ`, at `assume` use U1 and U2. | Required; may take U1 and U2 as hypotheses |
| E | Exhaustiveness: for a refining program, if round `n` is exhaustive, then for every `m ≥ n`, coherent `σ` and `v` with `sem σ (P m s₀) = value v`, some reported `(a, D)` has `σ ⊨ D` and `v = a[σ]`. From C1 and `Refining.searchAt_stable`, through the existing reduction. | Required; inherits C1's hypotheses |

Remove `Reference.Built` and `Reference.UnifySpec`, or keep them only inside theorems that record why they were wrong. The reference unifier and test U11 stay.

## Tests

As `#guard`s in `Tests.lean`. All existing tests (T1–T8, X1–X6, U1–U11, P1–P3, L1–L3, flags, early stop) must give the same answers and flags after G1.

| Test | Query or check | Expected |
| --- | --- | --- |
| N1 | A three-constructor type `Color.L` (red, green, blue) with `isRed`: `let c := free; guard (isRed c =:= false); c` | green, blue; exhaustive |
| N2 | `let p := free; guard (fst p =:= 1); p` on `Pair.L N.L N.L`, with `fst` matching the pair | one answer `(1, _)`; exhaustive |
| N3 | `(coin, coin)` and `let x := coin; (x, x)` again, after G1 | as P1 and P3 |
| W4 | `wellScoped` on the three ill-scoped maps above | false, each |
| W5 | `wellScoped` on every answer map of every other test | true |
| W6 | The `UnifySpec` counterexample: `[(0::x, ctor 0 0)].addBinds (bindsOf (hole x) 2)` | fails; and the binding list is not well-scoped for that map |
| V1 | For T1–T4 and U1–U9: for each reported `(a, D)` and a few valuations satisfying `D` built by hand, `sem σ (P n s₀) = value a[σ]` | holds |
| U12 | Extend U11 with ill-scoped binding sequences as negative cases: the real unifier must not be compared on them, and `wellScoped` must flag them | flagged |

## Acceptance criteria

- [ ] `lake build --wfail` succeeds; all tests pass as part of the build.
- [ ] No `sorry`, `partial`, `unsafe`, `implemented_by`, `partial_fixpoint` or `@[extern]`.
- [ ] Every lifted definition, including those using the n-ary `choice`, is structural and axiom-free (audit R6, R8).
- [ ] S1 and S2 are proved.
- [ ] W1, W2, U1, U2 are proved for `ctor` bindings and undecided aliases; U3 is proved.
- [ ] C1 and E are proved, with at most U1 and U2 (merge case) as hypotheses.
- [ ] `doc/reports/REPORT-2c.md` is written.

## Out of scope

- Metaprogramming and generated code (step 3; see `doc/TASK-3x.md`).
- Constraint theories, `BranchView`, `Step`, checkers (step 5).
- New proofs for `List.L` and `Pair.L`, beyond migrating them.
- Performance work: the restart search, list map and unhashed paths stay.
- A reference semantics for the source language (Q12). `sem` gives meaning to lifted values only.

## What to report back

Write `doc/reports/REPORT-2c.md` with:

1. **Status:** each acceptance criterion, met or not, and for each theorem: proved, proved under which hypotheses, stated, or missing.
2. **Design findings:** anything in `doc/DESIGN.md` or G1–G11 that proved wrong, unworkable or underspecified, with the evidence. This matters most.
3. **Choices made:** every decision this brief didn't fix, and why. In particular the exact form of `WellScoped` and of the G10 hypothesis.
4. **Proofs:** size and difficulty of each, and any definition that had to change to become provable.
5. **The n-ary node:** what migrating cost, and anything it made harder.
6. **Recommendations** for the generator (step 3): what shape of `=:=`, `narrow`, `sem` and invariant lemmas it should emit per type.

Don't edit `doc/DESIGN.md`; put proposed changes in the report.
