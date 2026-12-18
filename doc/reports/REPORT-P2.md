# Report: step P2 (one owner for the product lift; conservation for a free pair root)

18 December 2026 · brief: `doc/TASK-P2.md` · design: `doc/DESIGN.md` D28, D39, L14, L16, Q21, Q24 · review: `doc/REVIEW-B2-P1-U1.md` §2 · code: `Cleap/Std/Prod.lean` (new, the owner), `Cleap/Std/HoleSW.lean` (new), `Cleap/Meta/Connect.lean`, `Cleap/Meta/Goodness.lean`, `Cleap/Meta/Typing.lean`, `Cleap/Meta/Capability.lean` (one message) · tests: `Cleap/Bridge/ProdLegA.lean`, `ProdLegB.lean`, `ProdDiamond.lean`, `ProdNoOwner.lean`, `PairTypingTests.lean`, `TypingSourceTests.lean` · trace: `doc/TRACE.md` §55

**Status: complete, P2.0 to P2.3.**

- PRs: P2.0 and P2.1 in PR 128 (merged); P2.2, P2.3 and this report in PR 130.
- Every new theorem depends on at most `propext` and `Quot.sound`; the table's lemmas on none. The axioms are pinned and the audit counts re-pinned.
- The statements of `answers_iff_raw`, `answers_iff_raw_scoped` and `TermTyping.Typed` are unchanged.
- The registry keeps nine `source` results.

> **Pairs now have one owner, and a free pair root with a scalar result conserves.**
>
> - `Prod.L` and its table live in one module, `Cleap.Std.Prod`, which `Cleap` imports. Deriving it anywhere else is refused, naming the owner. Two legs over different field types and a third module importing both build, where before the import failed.
> - Scope for a free pair came from goodness, with no direct scope proof: the match site on a pair is now proved good through a scope table for pairs, the query gets `q.good`, and `Completes.good_scoped` gives the premise of `answers_iff_raw_scoped`.
> - `#logic_typing` and the refusal of `source` now tell apart four cases: generated, generation off with no hand proof, a hand proof of the fixed statement, and an unsupported shape (plus a `q.typed` of another statement).

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| P2.0 / H1 before | Pinned. At main `7b9bcd6`, a module importing `Cleap.Bridge.Target` and `Cleap.Tests.Basic` fails: `import Cleap.Tests.Basic failed, environment already contains 'Prod.L.ctorElimType' from Cleap.Bridge.Target`. A failing import cannot be a build target, so the pin is this text | this report; PR 128 |
| L1 | Done. The owner runs the same `deriving Lifted` as the user modules did, and the table is the same declarations, now ordinary source instead of a string elaborated after the lift. The P1 results for `e1p` and `e5` hold unchanged with the import | `Cleap/Std/Prod.lean`; `#logic_record e1p`, `#logic_record e5` (`PairTypingTests.lean`), `Capability.lean` pins |
| H1 after | Done. Both legs import the owner, and the join imports both | `ProdDiamond.lean` |
| H2 | Done. Every one of the 115 constants under `Prod.L` comes from `Cleap.Std.Prod`; a typing lemma proved in one leg (`ProdLegA.pairTY`) is used in the join; both legs' generated typing proofs are used side by side | `prodModules`, `pairTY_here` (`ProdDiamond.lean`) |
| H3 | Done. `deriving instance Lifted for Prod` where the owner is visible: "`Prod` is already lifted: `Prod.L` comes from module `Cleap.Std.Prod`; its lift has one owner …". Where it is not visible: "`Prod` is lifted only by its owner `Cleap.Std.Prod`: import it instead …", and nothing is declared | `ProdDiamond.lean`, `ProdNoOwner.lean` |
| L2 | Done. `firstFree.typed`, `firstFree.good` (`GoodAtEveryFuel`), and `firstFree.wellTyped_iff_raw : ∀ v, answers firstFree.ctx firstFree.L v ↔ answersRaw firstFree.L v`, generated, by `answers_iff_raw_scoped` | `PairTypingTests.lean` |
| L3 | Done. `linkedFree` (a free pair, `(a =:= b) &> a`): typed, good, conserving | `PairTypingTests.lean` |
| H4 | Done: `#logic_typing firstFree` reports "typed: firstFree.typed; conserving: firstFree.wellTyped_iff_raw" | `PairTypingTests.lean` |
| H5 | Done. Generation off without a hand proof: "not typed: typing generation is off here …, and there is no hand-written `q.typed`", and `source` is refused with that reason. A hand proof: "typed by hand: q.typed (the fixed statement, checked; generation is off here)", `source` registers with `q.typed` in its evidence. Unsupported (a pair-valued result): its own reason. Also a `q.typed` of another statement: "not the fixed statement", in both places | `hOff`, `hHand`, `hPairRes`, `hWrong` (`TypingSourceTests.lean`) |
| H6 | Done. A nested pair: "continuation argument type `Prod.L (Prod.L …) …` has no typing lemmas" (unchanged). A pair-valued result: "a pair-valued result: pairs are typed as scrutinees and arguments only (Q24); a pair result needs a semantics and instances for `Prod.L`" | `e5n` (`PairTypingTests.lean`), `hPairRes` (`TypingSourceTests.lean`), `pairN` (`Cleap/Tests/SortedAnswers.lean`) |
| H7 | Unchanged: the malformed-pair and consistent-alias examples of P1 build as pinned | `Cleap/Tests/ScopedProducts.lean`, `ScopedConservation.lean`, not edited |
| Checks | `lake build --wfail`, `lake test`, `check-forbidden`, `check-classical` (new modules listed), `check-compat`, `check-source-deps`, `test-checks` pass | CI |

## 2. Design findings

**F1. The owner pattern: refuse every other derivation, so independent lifts never meet (O1, O2).**

- O2 asks for a diagnostic naming both when two independent derivations meet at an import. Lean reports such a clash while importing, before any of our code runs, so no elaborator can name both.
- The handler therefore refuses `deriving Lifted` for `Prod` anywhere but in the owner (`checkLiftOwner`, table `liftOwners`). The two messages name the owner, and the first also the module the visible lift came from. Independent derivations cannot exist, so they cannot meet.
- `Cleap` imports the owner. A module that imports only `Cleap.Meta.Surface` (as `Cleap.Tests.Basic` does) imports the owner itself.
- Choice recorded: refusal, not a no-op. A no-op would leave a `deriving` line that does nothing, and a module without the owner in scope would still get no lift.

**F2. Does the pattern generalise?**

- To other standard types (`List`, `Option`, `Bool`, which `Cleap.Tests.Basic` still derives locally): yes, mechanically. Add a row to `liftOwners`, a module under `Cleap/Std/`, and the type's tables there. What stays per type: a typing table (as `Prod.L.TY`) and a scope table (as `Prod.L.SW`) when the type is not connected to a reference. `List` and `Option` are sums, so their tables need O7's constructor-dependent field types first.
- To user types shared between modules: the natural owner is the module that defines the type. `deriving Lifted` in the `deriving` clause of the definition already gives that. The gap is `deriving instance Lifted for T` in another module, which can make a second owner. Proposal: refuse that for every type whose defining module is a Cleap client, by the same check, with the defining module as owner. Types from core or other libraries need a registered owner, as `Prod` has.

**F3. Scope for a free pair came from goodness (O4); no direct scope proof was needed.**

- Before this step, goodness covered match sites only on connected scrutinee types. A pair scrutinee had no scope predicate, so `firstFree.M1` had no goodness, and the query none.
- The owner now declares a scope table: `Prod.L.SW Gc` (fields scoped by their own `ScopeShape`), `Prod.L.instScopeShape`, and the walker's lemmas `Prod.L.mk_good`, `Prod.L.hole_good`, `Prod.L.narrow_good`. The goodness generator accepts a pair as scrutinee, argument or continuation argument (`isGoodPair`, `scrutSW`).
- Narrowing a hole of a pair makes two holes of the field types, so its lemma needs "a hole in scope is scoped" for any field type. `ScopeShape` has no such rule. A small class `Cleap.HoleSW` (`Cleap/Std/HoleSW.lean`) carries it; `deriving Lifted` gives every connected type an instance. The runtime's classes are unchanged.
- The typing generator then states scoped conservation whenever the context is not flat and `q.good` exists: `answers_iff_raw_scoped` with `⟨q.typed n, Completes.good_scoped (q.good n)⟩`. Connected types get `T.L.instConservesScoped` by transport (`Transport.conservesScoped`), beside `instConserves`.
- O5 is kept: narrowing decides the pair before its fields are used, so the fields are in scope only under a decision on their own parent.

**F4. What a pair-valued result needs beyond instances (Q24's third capability).**

- A `Semantics (Prod.L α β) (α' × β')`: a pair's value is a pair of field values, and a field's value is read under the same valuation, so sharing between the fields is kept (the joint reading of P1's `JointOn` already works this way).
- `TermTyping`, `Conserves`/`ConservesScoped`, `Agrees` and `Completes` instances for `Prod.L`. `Completes` is the expensive one: search would have to probe a pair, which means normalising both fields under one decision map, and `has_instance` needs an instance for both at once.
- A faithful encoding of pairs at the source, and the source semantics' pair values for `source`.
- Not instance work: the observation. An answer to a pair-valued query is a pair of possibly open fields; whether "answers" means pairs of values or a joint relation over the roots needs a decision, and P1's `JointOn` suggests the joint form.

**F5. What the free pair root still lacks.**

- `iterates`: monotonicity evidence covers match sites on connected scrutinees only, so `firstFree` and `linkedFree` are not `Refining` programs and `exact` stays unsupported. The missing piece is an approximation order on `Prod.L` (a table like `Prod.L.SW`, with `ApproxOrder` and the monotonicity lemmas of narrowing).
- The bound on alternatives of step S4 (`T.L.AW`, `instLawfulAlts`): "scrutinee type `Prod.L …` has no bound lemmas". `Prod.L` is not connected, so the connected types' emissions don't apply; it needs the same per-table lemmas. Both are the same pattern as F3 and belong in the owner.

**F6. Diagnostics no longer conflate disabled, unsupported and hand-proved (O6).**

- `Cleap.Meta.typingSource` classifies a query's evidence once: generated, by hand (the fixed statement checked by `isDefEq` against `fixedTypedStmt`), a declaration `q.typed` of another statement, or absent with the generator's reason.
- `#logic_typing` and the refusal of `source` both read it. Before this step a hand proof was invisible to `#logic_typing` (it reported the generator's reason, "typing generation is off here", even when `q.typed` existed), and a `q.typed` of the wrong statement was refused with the off reason.
- A hand proof gets no generated conservation; its user proves what they register, as `e5o` does with `answers_iff_raw_of_noData`.

**F7. Sums (O7): nothing here blocks constructor-dependent field types.**

- The product table types a field by its position (`typeCodeOf_arg`), which is right for a single-constructor type. Nothing outside `Cleap.Std.Prod` assumes it: the generators look up tables by name, and the scope table follows the parent's decision (`(i, 2) :: Γ`), which is where a constructor-dependent typing would read the constructor.

## 3. Proposals for `doc/DESIGN.md` (not edited)

1. **Q24**: record the three product capabilities with their state: scrutinee and argument (P1.3), a free pair root with a scalar result (P2.2: typed, good, conserving; not yet iterating or bounded, F5), a pair-valued result (not started; F4 lists what it needs).
2. **D39 / O6**: record that a hand proof counts only with the fixed statement, checked at display and registration, and that diagnostics distinguish the four sources of F6.
3. **New, ownership (F1, F2)**: a lifted type has one owner, the module that lifts it; a type from outside Cleap clients has a registered owner under `Cleap/Std/`; `deriving Lifted` elsewhere is refused. Extend the check to user types (F2).
4. **L-list**: products have tables for typing and scope in the owner; approximation and the bound on alternatives are next (F5).
