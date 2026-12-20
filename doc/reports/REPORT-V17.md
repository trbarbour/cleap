# Report: step V17 (what identifies a use: renaming, permutation, and a link from the lifted body)

20 December 2026 · brief: `doc/TASK-V17.md` · design: `doc/DESIGN.md` Q25 · code: `Cleap/Bridge/Regions.lean` (section "Step V17"), `Cleap/Meta/CaseTree.lean` (`LamSupply`, `LiftSummary.lamSupply`, `freshLam`), `Cleap/Meta/Lift.lean` (`liftLambda`, under-applied calls), `Cleap/Meta/PairTarget.lean` (`#logic_summary` emits `u.lam<i>.supply`) · tests: `Cleap/Bridge/V10Tests.lean`, section `V17`; registration and rollback fixtures in `Cleap/Bridge/E5Registration.lean` · trace: `doc/trace/V17.md` (section 137 of the old `doc/TRACE.md`)

**Status: V17.1 to V17.5 complete. L1 and L2 are proved in general. L3 holds for V15's and V16's fixtures, at test level.** No statement of V13, V15 or V16 is weakened: their definitions and theorems are unchanged. The only V16 outputs that moved are four `#logic_summary` pins, which now also list the new `u.lam0.supply` declaration. Axioms are unchanged: every new theorem depends on at most `[propext, Quot.sound]`.

Fable was consulted once, after V17.1 and V17.2 were written (ruling of 20 December, no escalation; `/mnt/project-files/v17/fable-ruling.md`). The ruling fixed R6's form, the supply-mode record and the composite of V17.1 and V17.2.

## Three findings for Tim

1. **The multiset comparison hid no difference between emitted records, and could not.** Every emitted summary is flat: each use has the identity `[i]` (`v17_l1_fixtures`). On flat records `sameUses` gives the same verdict as `SameHistory` (R3, `sameHistory_of_sameUses`). The difference shows only once identities nest, which happens after instantiation. `twiceInst` is `twiceF` with `useTwice`'s lambda bound by its recorded mode. Against its flat relabelling, `sameUses` accepts and `SameHistory` refuses (`v17_t5_nested`). The brief's pair (T1) is the same case written by hand.
2. **One substitution is invisible to identity.** `addC` and `addTwo` have the same history: a delegation to the level at `[0]` and an allocation at `[1]` (`v17_t5_same`). If one record is given in place of the other, no intensional check sees it. Only the name the record was emitted under tells them apart (`recordOf`). Substituting `addD`'s record for `addTwo`'s body is refused by a proof (`v17_t5_substituted`).
3. **The link from body to record is test-level. No production check consumes an emitted record yet.** `sharedRecSupply` and `recCallFault` are unchanged (R7). Section 3 lists what each still guards and what retiring them needs.

## 1. Theorems and tests

| Item | Status | Evidence |
| --- | --- | --- |
| V17.1, R2 | Done | `Renames ρ a oa b ob`: injective on `a`'s identities; prefix relation preserved and reflected; origins name identities of `a`; renaming gives `b` and `ob` up to order. `SameHistory := ∃ ρ, Renames …` |
| L1 | Done, in general | `sameHistory_refl` (on records with `OriginsIn`), `sameHistory_symm` (the inverse `invOn` is computable), `sameHistory_trans`; `sameUses_of_sameHistory`; R3's converse `sameHistory_of_sameUses` (premise `Flat` on both sides, no origins); `Renames.ident_eq_iff` (repeated references) |
| R2's check | Done, sound | `historyCheck`: candidate matchings (`renCandidates`), each checked by `renamesB`; `renamesB_sound`, `historyCheck_sound`. Completeness is not proved, so a `false` is never reported as `¬ SameHistory`: every negative is a proof (`not_sameHistory_of_nested`, or the contrapositive of `sameUses_of_sameHistory`) |
| T1 | Done | `v17_t1`: `sameUses` accepts; `¬ SameHistory`, proved; `historyCheck` refuses. `v17_renamed`: a renamed reordering is accepted |
| V17.2, L2 | Done, in general | `ownRel_renumber`, for any table: owners distinct, `ValidParents`, a renumbering injective on owners, and a permutation give `ownRel` up to order. For a summary's table: the closed forms `ownRel_ownTable` and `rootRel_ownTable` (no owner number occurs); `ownTable_perm` (any reordering of a summary that passes the identity check); `ownTable_renames` (Fable's composite: under a consistent renaming, the edges up to order and the folded root uses with identities mapped) |
| T4 | Done | `v17_t4`: a dangling parent fails `ValidParents` and `check`, and without the premise `ownRel_renumber`'s conclusion is false |
| V17.3, R5 | Done | `LamSupply` recorded by the lifter where it builds the value (`liftLambda`, under-applied calls); `#logic_summary` emits `u.lam<i>.supply : SupplyMode`; an absent record is refused with R8's wording. `bindByMode` and `instantiateByMode`; `bindByMode_fresh` (= `bindRebased`) and `bindByMode_captured` (= V15's `Closure`) |
| T3 | Done | `v17_modes`; `v17_t3_fresh` (two applications at `[0, 0]` and `[0, 1]`); `v17_t3_captured` (one capture, refused); `useShared`: `v17_t3_record` (record level) and `v17_t3_value` (value level: answers 0 and 2, never 1), kept apart |
| V17.4, R6, L3, T2 | Done, at test level | `emittedHistory` (walker against emission, under R2): true on `addC`, `addTwo`, `addD`, `twoHaz`, `twiceF`, `coinsAt`, `usePartial`. Lambdas read standalone, each tied to the lifted body: `useTwiceLam`, `usePartialLam`, `lamCoinsLam` by `rfl`; `lamRecLam` by its equation lemma. All four agree. `v17_l3_coinsAt` is one link as a theorem, on the pinned reading `coinsWalked` |
| T5 | Done | `v17_t5_substituted`, `v17_t5_same`, `v17_t5_nested`; `mutConst`: `recordOf` refuses, since it has no record; `v17_t5_swapped` (conformance, as in V16) |
| V17.5, R7 | Done | Section 3 |
| T6 | Done | V13's, V15's and V16's tests unchanged; all pass |
| Criteria | Done | `lake build --wfail`, `lake test`, `lake exe inventory`, `lake exe coverage` and the check scripts pass; the walker's doc comment lists its unsupported cases |

## 2. Design findings

**F1. Which shapes got an equation and which a conformance proof (R6).**

- **Equation, by the sound checker against the walker's reading of the actual body:** `addC`, `addTwo`, `addD`, `twoHaz`, `twiceF`, `coinsAt`, `usePartial`.
- **Equation, for lambdas read standalone:** `useTwice.lam0`, `usePartial.lam0`, `lamCoins.lam0`, `lamRec.lam0`.
  - The standalone definitions are tied to the lifted body by `rfl`, or for `lamRec` by its equation lemma. That tie is definitional equality, not syntax. The walker reads the standalone definition syntactically.
  - This covers higher-order arguments (`twiceF`), partial application (`usePartial`) and membership of a recursive group (`lamRec`'s lambda delegates to `lamRec.G` by name).
- **Conformance only:** V15's hand-written callback (`hoLevel`, `kRef` against `kDesc`; `v16_f3`). The lifter records nothing for it. Conformance is inclusion, not history.
- **Absence of provenance:** `mutConst`. It has no record (`recordOf`, R8's wording), and the walker refuses it. Conformance does not catch it (`v16_t3_conforms`).

**F2. Origins.** The walker reads no origins. So origins are compared only between emitted records. `OriginsIn` holds on the fixtures, which is what makes `SameHistory` an equivalence there.

**F3. Captured data is not a supply mode (R5).** An under-applied call's non-variable arguments are bound by `let` outside the closure (`partialApp`), so they are shared captured data. `useShared` shows the shared case:

- **Record level:** the choice is in the unit's record once, with origin `c`, and absent from the lambda's.
- **Value level:** only results consistent with one choice of `c` occur.

The first fixture used `V7Tests.addC`, which has a choice of its own, and its four answers mixed the two sources. The fixture now uses a deterministic `addP`.

**F4. Core lemmas that depend on `Classical.choice`.** `List.isPerm_iff`, `List.perm_cons_erase` and `beq_self_eq_true` at `List Nat` depend on `Classical.choice` in Lean 4.25.0. `Regions` therefore has `perm_cons_erase_nc`, `isPerm_sound`, `isPerm_complete` and `isPerm_iff_nc`, and the proofs use `beq_iff_eq.mpr rfl`.

**F5. Choices (small, reversible).**

- R2's renaming is a total function `ρ`, constrained only on the identities of the source record. The inverse is built computably with `find?`.
- The checker searches candidate matchings, then verifies one. Its refusals are not proofs.
- `SupplyMode.captured` carries a path. The lifter records `captured` nowhere today, and `#logic_summary` refuses a `captured` record, since that record carries no path.
- T1's lists and the tests are in `V10Tests`. `Regions` holds the general lemma `not_sameHistory_of_nested`.

**F6. What the change cost outside the step's files.**

- New fixtures: `addP` and `useShared` in `V10Tests`; `e5twice` and `e5useTwice` in `E5Registration`, which carry the registration and rollback tests of the new declaration.
- Re-pinned:
  - `AuditAll`: 2565 declarations and 8833 proofs (+21, +41).
  - `E4Boundary`: 14631 and 17690 visited.
  - `P15Inventory`: 215 programs without keys (+3). The new causes are `twiceF`'s callers in `V10Tests` and `E5Registration`.
- `V10Tests` imports `Cleap.Tests.Basic`, for `answers` in `v17_t3_value`.

## 3. What the production refusals still guard (V17.5, R7)

| Check | Guards | Retired by R6 for this shape? | What retiring it needs |
| --- | --- | --- | --- |
| `sharedRecSupply`, the identity part | Two occurrences of a recursive call in `G.eq_def` at one supply. These are two identities, and `mutTwo` is the regression | No | A production link from the body to its record. Form (c) of Fable's ruling: a record-guided syntactic validator that matches each `site n s` and `idAt n s` occurrence of the elaborated body one to one with a record, by digit, receiver and position (the unit's body or lambda `i`). Then `identCheck` on the record replaces the occurrence count |
| `sharedRecSupply`, the literal-site part | A recursive call whose digit or base is not a literal site of the level's supply (digit aliases) | No | The same validator, which needs every site as a literal; the lifter emits only literals |
| `recCallFault` | A recursive call outside a data position, a function given to a modelled consumer, or a binding's whole value. One occurrence could then stand for several calls after inlining (`mutConst`'s `dup … constK`) | No | The validator must also check each recursive call's position, as `recCallFault` does. The record alone cannot see `mutConst`: its history equals `addTwo`'s |
| Both, for hand-written levels | Everything the lifter does not record | Never by R6 | Hand-written levels have no record (R8). The conservative path stays |

R6 is proved here only at test level, so no shape qualifies for retirement (R7).

## 4. Proposals for `doc/DESIGN.md` (not edited, per the brief)

- **P1.** In Q25, name the three claims (R1) and their checks: `sameUses` and `Covers` or `ConformsRef` for inclusion, `SameHistory` for history, and the semantic equations for outputs.
- **P2.** Make form (c) of the link the next step towards retiring `sharedRecSupply` for lifted code: a record-guided validator in production, emitted next to `#logic_summary`, with `mutTwo` and `mutConst` as its regressions.
- **P3.** Record that two lifted bodies can have one history (`addC`, `addTwo`). Where provenance matters, a record is identified by the name it was emitted under, not by its content.
- **P4.** Let the walker read a lambda standalone in general, given a definitional tie to the lifted body. Or have the emitter emit the standalone definitions, so that L3 covers lambdas without hand-written copies.
