# Task brief: step P1 (products: scoped conservation, typing of pairs, the pair queries restored)

17 December 2026 · Drafted by Claude for Timothy Barbour · Follows `doc/REVIEW-81-95.md` §1 ("P1 needs a stronger premise than flat conservation") and §2 (T6), `doc/reports/REPORT-N2.md` §§2, 4, 9, 10, `doc/reports/REPORT-R2.md`, and `doc/DESIGN.md` D28, D30, D39, Q21, Q24, L14, L17

## Goal and scope

Step N2 proves that well-typed answers lose nothing, for a typed program over a context with no product root (`answers_iff_raw`, under `FlatCtx`). Products are left out: a malformed pair head forces the witness, whose components disagree with the children repaired one by one. Two registered queries, `e1p` and `e5`, match on a pair and so hold `sourceRaw`, not `source`.

Dropping `FlatCtx` is not enough. Astra's example was run on `main` at `09eee4e` (Lean 4.25.0), and all four facts hold:

```lean
-- Roots p = [0] and q = [1] are pairs of numbers.
def Γ : TypingCtx := fun pth => if pth = [0] ∨ pth = [1] then some (.data (.prod .nat .nat)) else none
def p : ID := .prog [0]
def q : ID := .prog [1]
def D : Binds := [(p, .alias q), (.arg 0 p, .ctor 0 0), (.arg 0 q, .ctor 1 1)]
-- Malformed pair heads `app 0 []` at both roots; zero at p₀; `succ zero` at q₀.
def σ : Valuation
  | .arg 0 (.prog [1]) => .app 1 [.app 0 []]
  | _ => .app 0 []

theorem compat : Compatible Γ D                 -- every entry passes the local type test
theorem coh : Coherent σ
theorem raw_sat : satB σ D = true               -- the raw guard succeeds
theorem no_typed (τ : Valuation) (hc : Coherent τ) (ht : WellTypedValuation Γ τ) :
    satB τ D = false                            -- no well-typed witness
```

The map decides a field of each pair without ever deciding the pair. It is `Compatible`, and it violates scope as S1 below states it. So the product case of conservation needs scope as a premise: every child the program inspects is justified by a decision on its parent, along that path.

Parts, in stop order:

- **P1.0** Pin the example above, and the positive control.
- **P1.1** A repair that works on products.
- **P1.2** Scoped conservation.
- **P1.3** Typing of pair scrutinees, and `e1p` and `e5` back to `source`.
- **P1.4** The pair-valued form of V2's T6.
- **P1.5** (Optional) `Prod` connected to the generator as a free root.

This step follows `doc/TASK-B1.md`: wait until its part B1.2 (the capability record) is merged, since P1.3 registers through it. `doc/TASK-K2.md` can run beside this step; it doesn't touch the typing modules.

You may edit `KicsLean/Sorts.lean`, `SortedModel.lean`, `SortedAnswers.lean`, `SortedGeneric.lean`, `SortedUnify.lean`, `Products.lean`, `ProductQueries.lean`, `Cleap/Meta/Connect.lean`, `Typing.lean`, `Cleap/Bridge/Capability.lean` (the two rows only), and their tests. Don't change the statements of `answers_iff_raw`, `wellTyped_success` or `Conserves.sem_repair`; add the scoped forms beside them and derive the flat ones if that is easy.

Where the design and this brief disagree, follow this brief and record the disagreement. Where neither decides something, choose, keep the choice small and reversible, and record it. **If time runs out, stop in the order above.**

## Decisions fixed for this step

| # | Question | Decision |
| --- | --- | --- |
| S1 | The premise | Scope, as a property of the typed term: a guard's bindings and a match's decisions mention a child ID only under a decision on its parent made earlier on the same path, or made in the same binding list before it. State it once (an extension of `TermTyping.Typed`, or a second predicate beside it) and say which. |
| S2 | The repair | From the roots down. At a typed ID, keep a legal constructor head and repair its fields recursively at their field type codes; at a malformed head, take the canonical inhabitant. Children are then read off the repaired parent, not repaired one by one: where the parent's head was legal, the child's repair equals the field's; where it was malformed, the child takes the inhabitant's component. |
| S3 | Coherence | The repaired valuation is coherent by construction of S2. This is where the flat repair fails for products, so prove it first. |
| S4 | What the repair must keep | It fixes well-typed trees; it keeps a successful constructor test at an ID in scope; it maps equal trees at equal type codes to equal trees, so aliases survive; it keeps every demanded path. Under S1 these give the same value at the same fuel. |
| S5 | One invariant | Scope and type compatibility of a map become one invariant, preserved by every search step, behind one per-type interface (D28). If that refactor is large, state the combined invariant, prove the search preserves it for the reference signature, and leave the interface for a later step; say which. |
| S6 | Pair scrutinees first | Typing a `match` on a pair needs the pair's two fields typed under its one constructor. It doesn't need a pair as a free root. Do it before P1.5, so that `e1p` and `e5` don't wait for general products. |
| S7 | Sums | Out. A field's type code still depends only on its position (Q21). |

## Theorems

| Id | Statement | Requirement |
| --- | --- | --- |
| X1 | The example: `compat`, `coh`, `raw_sat`, `no_typed`, and a statement of which scope condition `D` violates (S1) | Required, pinned |
| X2 | The product repair is coherent and well-typed for any context of numbers, Booleans and pairs | Required |
| X3 | The repair fixes well-typed valuations, keeps constructor tests in scope, and keeps aliases between IDs of one type code | Required |
| X4 | **Scoped conservation**: for a term that is typed and scoped at every fuel, a coherent success for `v` has a coherent well-typed success for the same `v` at the same fuel; `answers S P v ↔ answersRaw P v` follows, with no `FlatCtx` | Required |
| X5 | The flat theorem is the special case (or: why it is not, in one paragraph) | Wanted |
| X6 | `e1p.typed` and `e5.typed`, generated; their `source` rows registered through B1's record | Required for P1.3 |
| X7 | The joint relation of `t6` over both IDs: the pairs `(x, y)` with `x = y + 1` and `x ≤ 2` are exactly `(1, 0)` and `(2, 1)` | Required for P1.4 |

## Tests

| Test | Check | Expected |
| --- | --- | --- |
| C1 | **Positive control.** Both pair roots opened (decided as pairs) and aliased, with one decision on the shared first field | A well-typed witness exists; the repair of an ill-typed witness keeps the answer, with an arbitrary value at the shared field |
| C2 | The example with only one root opened | State and pin which side it falls on |
| C3 | A pair root never inspected, with a malformed encoding in the raw witness | The answer survives (the pair analogue of N2's T3) |
| C4 | `#logic_typing e1p`, `#logic_typing e5` | Typed and conserving; the old refusal messages are gone |
| C5 | A mutant of `t6` with `x = 2 − y` on the same two values of `y` | Has the same projection `{0, 1}` on `y` and a different joint relation; not paired with `t6`'s source |
| C6 | R2's `separates` and the cross-type alias counterexample | Unchanged |
| C7 | (P1.5) A query with a free pair and a constraint linking its fields | Answers as a relation over both fields; a well-scoped map for the product-typed variable |

## Acceptance criteria

- [ ] Every check of `doc/CHECKS.md` passes; axioms pinned; the audit re-pinned.
- [ ] P1.0: X1, C1–C3. P1.1: X2, X3. P1.2: X4, X5.
- [ ] P1.3: X6, C4; the registry has nine `source` results and no `sourceRaw` left for want of typing.
- [ ] P1.4: X7, C5. P1.5 if reached: C7.
- [ ] `doc/TRACE.md` gains section 46. `doc/reports/REPORT-P1.md` is added.

## Out of scope

- Sums and constructor-dependent field types (Q21).
- Capsules over constrained computations. They hide private variables, and they wait for X4.
- The generated branching bound (Q20), unless P1.5 is reached and needs it.
- Lists.

## What to report back

In `doc/reports/REPORT-P1.md`: the status of each criterion and theorem; **design findings** against D28, D39, Q24 and S1–S7, with evidence (this matters most). In particular: the exact form of the scope premise and whether generated programs satisfy it by construction; whether scope should join `Typed` or stay a separate predicate; whether S5's single invariant is worth its refactor now; what the repair would need for sums; and whether any theorem of step R2 becomes a corollary. Don't edit `doc/DESIGN.md`; propose changes in the report.
