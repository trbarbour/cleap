# Report: step N1 (generated sort contexts and branch instances)

16 December 2026 · plan: Fable's design review after step C3d, slices N0 and N1 (there is no TASK brief; this report records the plan) · design: `doc/DESIGN.md` D28, D37, J1 · code: `KicsLean/BranchTransport.lean` (new), `KicsLean/AtomGuard.lean`, `Cleap/Meta/CaseTree.lean`, `Cleap/Meta/Lift.lean`, `Cleap/Meta/Connect.lean` · tests: `Cleap/Tests/AtomSurface.lean`, `Cleap/Bridge/AtomPaired.lean` · trace: `doc/TRACE.md` §35

> **A program over a generated type now runs and is reasoned about at its own type, under a context the generator writes.** Each lifted definition gets its sort context `f.ctx`, and each connected type gets `SortedTerm` and `BranchTerm` by transport. Astra's two branches are paired with the source at the generated type and under the generated context (`two_paired_L`), with no hand context and no `toRef`.

Every theorem depends on at most `propext` and `Quot.sound`, and the axioms are pinned. The generated declarations are structural and axiom-free (audit).

## 1. Plan and status

| Slice | Item | Theorem or test | Axioms |
| --- | --- | --- | --- |
| N0 | Astra's two branches exact for every valuation (the grid check stays) | `two_exact_all` | pQ |
| N1 | `SortedTerm` and `BranchTerm` by transport across `RefIso`, given `toRef` commutes with `hole` and `guard` (`RefHom`) | `Transport.sortedTerm`, `Transport.branchTerm` | propext |
| N1 | The generator emits `T.L.refHom` (by `rfl`), `T.L.instSortedTerm`, `T.L.instBranchTerm` for every connected type | `Cleap/Meta/Connect.lean` | |
| N1 | The joint denotation by transport | `Transport.answersA_iff` | propext |
| N1 | The generator emits `f.ctxR` and `f.ctx` | `Cleap/Meta/Lift.lean` (`emitSortCtx`) | |
| N1 | Generated contexts equal the expected ones: Peano, Boolean, product, nested product, a call | `rfl` examples in `AtomSurface` | |
| N1 | The search on the generated type under the generated context gives `two_row`'s row; a wrong-sort context is refused | `two_row_gen`, `two_row_badSort` | |
| N1 | The pairing at the generated type | `two_answersA_L`, `two_paired_L` | pQ |

pQ = `[propext, Quot.sound]`.

## 2. The generated context

A site of a lifted definition is a choice (`<|>`), a logic variable (`free`), a guard (`=:=`, `atom!`) or a call. Site numbers are unique across everything one `@[logic]` definition lifts, and `Supply.site n s = n :: s`, so a root ID's path read backwards lists the sites from the outermost call inward. `f.ctxR` reads that list:

- a choice's site is `branch`;
- a logic variable's site is `data s`, where `s` is the sort of its type: `nat` for a type connected to `KicsLean.N.L`, `bool` for one connected to `KicsLean.Bool.L`, `prod a b` for a product;
- a call's site continues in the callee's context: the definition's own (`callSelf`) or another definition's `g.ctxR`;
- anything else has none.

The recursion is structural (on the path), and the audit finds `ctxR` and `ctx` structural and axiom-free. Guards decide nothing, so their sites need no entry (`ConstraintOK` of an atom is `True`; a binding's variables are logic variables or their children).

**No context** is generated when a site's path isn't static: a site inside a lambda, an application of a function value, a partial application of a definition that takes a supply, a logic variable of a type with no sort, or a call of a definition that has no context (`twice`, `useTwice`, pinned). The first reason is recorded in the lifter's state.

## 3. Findings

- `toRef` commutes with `hole` and `guard` by definition for every generated type, so the transport needs no proof from the generator beyond two `rfl`s.
- The hand context `ctxTwo` gave every root but the choice the sort `nat`. The generated one gives a sort only to `x`; the proofs (`sortOf_two`) are simpler with it.
- Products have a sort in the generated context, but the generated `Prod.L` has no reference shape and so no `SortedTerm`; a search over products at the generated type waits for a reference shape for `Prod` (`KicsLean.Pair.L`).

## 4. Open

- Typedness evidence: the sorted theorems take `SortedTerm.Typed S (P n s)`, which is still proved by hand. A generated proof (a walker like `cleap_good`, with `linAtom_typed` already available) would make them unconditional for generated programs.
- N2: `answers` requires `Sorted` (awaits Tim's decision).
- A reference shape for products.
