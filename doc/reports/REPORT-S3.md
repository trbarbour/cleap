# Report: step S3 (source slice with unknowns, and source claims bound to the source)

16 December 2026 · brief: `doc/TASK-S3.md` (as amended after `doc/REVIEW-55-61.md`) · code: `Cleap/Source/`, `Cleap/Bridge/`, `Cleap/Meta/Capability.lean`

A `source proved` label now means what it says. The statement it certifies is fixed in full: the term is the one the reader extracts from the query's declaration, and the encoding is the registered faithful encoding of the result type, whose four laws are proved and whose constructor list is checked against the type's declaration. Three true but useless theorems (a constant encoding, another tree with the same observations, the swapped encoding) are refused, and the refusals are pinned. The source layer gained numbers, unknowns, strict equality and guards, with eight examples proved in both directions and two wrong semantics as controls. Step R1's `positive` and `cyclic`, and a third open query that fails by binding alone, are paired with their source terms and registered as `source`. Every headline theorem uses at most `propext` and `Quot.sound`.

## 1. Status

### Acceptance criteria

| Criterion | Status | Evidence |
| --- | --- | --- |
| Every check of `doc/CHECKS.md` passes; axioms pinned | Met locally | `lake build --wfail` (227 jobs), `lake test`, `test-checks.sh`, `check-forbidden.sh`, `check-classical.sh` (seven new modules listed), `check-compat.sh`, `check-source-deps.sh`. Pins: `Cleap/Source/Axioms.lean`, `Cleap/Bridge/Axioms.lean`, `Cleap/Bridge/AxiomsOpen.lean`, `Cleap/Bridge/CapabilityFixtures.lean` |
| S3.0: C1–C5; `#logic_capabilities` output for the fixtures pinned | Met | Section 1.2 |
| S3.1 and S3.2: U1–U8, R1–R3, N3, N4 | Met | Section 1.2 |
| S3.3: X1, B1–B3, M4 | Met | Section 1.2 |
| `doc/TRACE.md` section 24; this report | Met | |
| S3.4 (optional, separate PR) | Met in the follow-up PR | Section 6 |

### Theorems and tests

"None" means no axioms.

**Registration (S3.0).**

| Id | Statement | Declarations | Axioms |
| --- | --- | --- | --- |
| C1 | The fixed statement: `statementOf .source q P` is `SourceLevel (source% q) Faithful.enc P`, nothing read off the theorem | `Cleap.Meta.statementOf`, `sourceTermOf`, `faithfulOf`; `Cleap.Bridge.SourceLevel` (`Statement.lean`) | meta code |
| C1 | `Faithful β a` with four laws; instances for `Bit` (as `bit`) and `Cleap.Tests.N` (as `nat`); the constructor list checked | `Faithful`, `Ctors`, `Preserves` (`Faithful.lean`); `instFaithfulBitBit` (`Capability.lean`), `instFaithfulNNat` (`OpenPaired.lean`); `checkFaithfulCtors`; `#logic_encoding Bit`, `#logic_encoding N` pinned | none to `propext` |
| C2 | `SourceLevel zero constEnc e2b.L` is true and refused as `source` | `CapabilityFixtures.c2_true`; refusal pinned | `propext` |
| C3 | `SourceLevel coin enc e2b.L` is true and refused; with `coin_equiv` it gives the fixed statement, which registers | `c3_true`, `coin_equiv`, `c3_source` (`SourceLevel.of_obs_iff`) | `propext` |
| C4 | `e1b`, `e1p`, `e2b`, `e3`, `e5` keep `source`, restated about `source% q` through `x1_*` | `e1b_source` … `e5_source` | `propext` |
| C5 | The swap is injective, onto and total, `e2b` pairs with it (true), and it is refused; it fails law 4; an instance that lists the constructors backwards to satisfy law 4 is refused by the constructor check | `swapEnc_injective`, `swapEnc_onto`, `swapEnc_total`, `swapEnc_not_preserves`, `c5_true`, `swappedInstance`; both refusals pinned | none / `propext` |
| G3 | A refused pairing registers as `paired` and is printed with its term and encoding | `Capability.paired`, `pairedOf`; `#logic_capabilities e2b` pinned | — |

**Source layer (S3.1, S3.2).** All in `Cleap/Source/`.

| Id | Statement | Declaration | Axioms |
| --- | --- | --- | --- |
| U1 | `let x := free; (x =:= zero) &> x` observes exactly `zero` | `Unknowns.u1_obs` | `propext` |
| U2 | `let x := free; (x, x)` observes exactly the diagonal | `u2_obs` | `propext` |
| U3 | `(free, free)` observes all four pairs | `u3_obs` | `propext` |
| U4 | `positive`'s tree observes exactly `succ w` for total `w` | `u4_obs` | `propext` |
| U5 | `cyclic`'s tree observes nothing | `u5_obs` | `propext` |
| U6 | `(x =:= succ y) &> ((x =:= zero) &> x)` observes nothing | `u6_obs` | `propext` |
| U7 | `let x := free; zero` observes exactly `zero` | `u7_obs` | `propext` |
| U8 | `let x := failed; let y := free; (y =:= zero) &> y` observes exactly `zero` | `u8_obs` | `propext` |
| R1, R2 | Weakening and renaming, both directions, re-proved over the new formers (`caseNat` binds under `Ren.lift`) | `Derives.weaken_iff`, `Derives.rename_iff`, `Derives.let_unused_iff` | `propext`, `Quot.sound` (unchanged) |
| R3 | Downward closure | `Derives.mono` | `propext` (unchanged) |
| N3 | Re-choosing an unknown at each use admits `(0, 1)` for U2 | `rechoose_disagrees_on_u2` | `propext` |
| N4 | Equality on agreement of approximations gives U5 the observation `succ zero` | `approxEq_disagrees_on_u5` | `propext` |

**Bridge (S3.3).** All in `Cleap.Bridge.OpenPaired` unless noted.

| Id | Statement | Declarations | Axioms |
| --- | --- | --- | --- |
| X1 | `source% positive = u4`, `source% cyclic = u5`, `source% u6q = u6`; a `match` on a number reads as `caseNat`; `free`, `=:=`, `&>` at `Bit` | `x1_positive`, `x1_cyclic`, `x1_u6q`, `x1_positiveM`, `x1_pred`; `ExtractTests.x1_usesFree`, `x1_guardedBit` (all `rfl`) | none |
| B1 | `SourceLevel (source% positive) Faithful.enc positive.R.run`, registered as `source` | `b1` (from `u4_obs` and R1's `answers_iff`) | `propext`, `Quot.sound` |
| B2 | The same for `cyclic`: both sides empty, registered | `b2` (from `u5_obs`, `cyclic_no_answer`) | `propext`, `Quot.sound` |
| B3 | `u6q` (U6 as a query) has no answer at any fuel, by binding alone; the pairing holds and is registered | `u6q_no_answer`, `b3` | `propext`, `Quot.sound` |
| M4 | `positiveM` (result a fresh `z`) answers `zero`; `zero` is not an observation of `source% positive`; so no pairing of the mutant with it holds | `positiveM_answers_zero` (`decide +kernel`), `m4` | `propext` |

`#logic_outcomes` pins `source proved` for `positive`, `cyclic` and `u6q`, with `iterates`, `good` and `exact` proved by the generator.

## 2. Design findings

**F1. Total-value equality (G7) agrees with the target's `=:=` on every open answer tried, and only total-value equality does.** B1–B3 prove the agreement for an alias with a residual (`positive`: the target reports one answer `succ _1`, the source observes every `succ w`), for an occurs-check failure (`cyclic`) and for a clash after binding (`u6q`). N4 shows the alternative failing exactly where the target's occurs check acts: with equality on a common approximation, `x =:= succ x` succeeds at `x := succ zero` (both sides agree on `succ ⊥`), so the source would observe what the target refuses. The source proof of U5 needs only that no number is its own successor (`Val.succ_ne_self`), applied to total values; the occurs check is the target's way of deciding the same fact on terms with holes. *Evidence:* `b1`, `b2`, `b3`, `approxEq_disagrees_on_u5`.

**F2. `Obs` is the extension of L17's relation, and that is all a source observation can be.** For a result that mentions an unknown, `Obs` is the set of total instances: `positive`'s one residual answer and the infinitely many ground answers `succ 0, succ 1, …` have the same observations, and U2 shows that a relation between components (the diagonal) is kept. What `Obs` cannot express is the *form* of the answer: one residual answer versus many ground ones, or which variables stay open. That information is operational (the search's normal forms and flags) and belongs to the target side; the `source` capability correctly says nothing about it. Consequence for D32: a `source proved` label certifies the denotation of the query, not the shape of its reported answers; a capability about shape would have to be stated against the search, as R1's P1–P5 are.

**F3. An unused unknown is quantified away once (G6), by the `let` rule alone.** U7 and U8 need no special rule: `let` chooses one approximation for its variable and may choose `⊥`, so an unused unknown neither fails nor multiplies, and observations are a set. No change to `Obs` was needed.

**F4. Law 4 (constructor preservation) cannot be a kernel-only law of a generic class.** "Each constructor of `β` goes to the source constructor of the same meaning" needs to name `β`'s constructors, which a class generic in `β` cannot do. The class states law 4 relative to a list of constructors that it carries (`ctors`), kernel-checked; that the list *is* `β`'s constructors, in the order the reader reads them, is checked at registration by `isDefEq` against the declaration (`checkFaithfulCtors`). C5 shows both halves are needed: with the constructors in order, the swap fails law 4 (`swapEnc_not_preserves`); with the list reversed, the swap satisfies law 4 and the meta check refuses it. **Proposal (D32):** generate the `Faithful` instance with `deriving Lifted`, from the same constructor reading the reader uses, so that users never write one and the check becomes an invariant of the generator.

**F5. The fixed statement makes the reader part of the trusted base of `source`, explicitly.** Before S3 the registered term could be anything; now it is the reader's output, computed at registration by elaborating `source% q` (through its syntax kind, so the generator's library still does not import the bridge). A wrong reader would make `source` certify the wrong term. The reader stays checked against hand-written trees by `rfl` (X1), and B1–B3 and C4 go through those equalities. A verified reader remains out of scope.

**F6. Two bridge modules cannot share an import closure with the tests.** `Cleap.Bridge.Target` and `Cleap.Tests.Basic` both write `deriving instance Lifted for Prod`, so no module can import both (Lean refuses the duplicate `Prod.L`). The open pairings therefore live in their own module (`OpenPaired.lean`) and the statement in a module that imports neither (`Statement.lean`). **Proposal:** derive `Lifted` for `Prod` (and `Bool`, which `=:=` needs) once, in the library, so that users and tests do not, and any two modules can be imported together.

**F7. The reader's alternative finder assumed constructors without fields.** `altFor` applied the matcher to a bare constructor, which fails for `succ`; it now applies each constructor to fresh variables. No existing reading changed (X1 of S2 still holds by `rfl`).

**F8. No runtime lemma was missing.** B3 needed only `ensure.L_sound`, `N.L.unify_sound` and the reference reading of the generated code, as R1's proofs do.

## 3. Choices this brief did not fix

| Choice | Made | Why, and how to reverse |
| --- | --- | --- |
| Type of `=:=` in the source | `bit`, success is `one` (the reading of `Bool.true`); `eq` derives `one` or `⊥`, never `zero`; `guard` continues on `one` | The surface `=:=` is `Bool`-valued and `&>` takes any `Bool`; reading `Bool` as `bit` keeps the reader uniform and gives `false &> x` its target meaning (failure). A separate success type would be a new `Ty` constructor and two reader cases |
| `caseNat` | Binds one approximation of the predecessor, as `let` does | Call-time choice for a pattern variable; no example depends on it beyond `x1_pred` |
| Unknown | `free` derives every approximate value, including `⊥` and values with `⊥` inside | G6 says "any approximation"; downward closure (R3) needs it |
| `paired` | A fifth registration kind, not a capability row: printed under the `source` row of `#logic_capabilities`, absent from `#logic_outcomes` | Keeps every pinned outcome line of other steps unchanged |
| Explicit route (G3) | A lemma, `SourceLevel.of_obs_iff`, not a second attribute | The user's equivalence turns the pairing into the fixed statement, which then registers by the ordinary check; no second trusted path |
| Encodings of pairs | None: `Ctors β (pair a b)` is empty | Pairs as query results are out of scope |
| N3's control | Substitution on closed terms, with no `caseNat` rule | N3 needs only `let`, `free` and pairs, as S1's N2 |
| Fixtures | In a module imported by nothing (`CapabilityFixtures.lean`), where `c3_source` replaces `e2b`'s registration | So the fixtures' registrations do not change any other pinned output |

## 4. Disagreements with the design

None with D32 or D34 as written. F4 refines D32's "faithful encoding": the constructor law is a kernel law relative to a constructor list plus a registration check, until the instance is generated.

## 5. What the next slice needs

1. **Function clauses with structural recursion** in the source: a `Ty` of functions is not needed if top-level definitions are a fixed signature, as in CRWL's program rules; `Derives` gains a rule for calls that unfolds one clause, and R1–R3 extend by induction on derivations rather than terms.
2. **`sumTo` as a paired theorem with its fuel bound:** the target side needs fuel `≥` the recursion depth of the answer; the paired statement becomes `Obs e (enc b) ↔ answers P b` with the target's `answers` already existentially quantified over fuel, so the bound is a lemma on the (T→S) side only.
3. **A rule for the checked conditional of `doc/TASK-E2.md`**, using S3.4's answer (section 6): the callee's argument order governs.
4. **Generated faithful encodings** (F4) and a single `Lifted` derivation for `Prod` and `Bool` (F6).

## 6. S3.4: which argument order governs a checked conditional (D35)

`Cleap/Tests/Precondition.lean`, section "TASK-S3, S3.4". The callee `subP` takes `a` then `b`; its condition `toNat b ≤ toNat a` names `b` first. One argument fails and the other is free.

| Query | Answers | Flags at fuel 0, 1, 4 | Pinned by |
| --- | --- | --- | --- |
| `aFailsBFree` (`a := failed`, `b := free`) | none | exhaustive; no narrowing cut, budget cut or `undecided` | `#guard`s; `aFailsBFree_fail` (the generated program is `fail` at every fuel, no axioms) |
| `aFreeBFails` (`a := free`, `b := failed`) | none | never exhaustive; narrowing cut | `#guard`s |

**The callee's argument order governs.** The emitted call is `rigidDec2 subP k a b` (`aFailsBFree_emitted`, by `rfl`): `a` is made known first, whatever order the condition names the arguments in. When `a` fails, the call fails before `b` is inspected; when `a` is free, it is narrowed first and `b`'s failure is met on every alternative, so the search never exhausts. If the condition's order governed, the two results would be swapped. **Finding:** the two queries have the same source meaning (no observation), but only one of them is exhaustive, so the order is observable in the flags and must be stated by D35's rule; making the order follow the condition, or deciding a failing argument before narrowing a free one, would make both exhaustive. Recommend that D35 state the callee's order as the rule, as now, and that a source rule for the checked conditional (section 5, item 3) record the flag difference as operational, not denotational.

The generated-code audit count in `Cleap/Tests/Audit.lean` rises by the two queries (595 declarations, 919 proofs).
