# Report: step G8 (a projection in a result; two private binders at once)

20 December 2026 · brief: `doc/TASK-G8.md` · design: `doc/DESIGN.md` D34, D41 (not edited) · plan: Fable's ruling on G8 (option A, the owner's open projection; no escalation) · trace: `doc/trace/G8.md` (TRACE G8)

**Status: G8.1 done (PR 253); G8.2 and G8.3 done (this PR). For G8.3, the sequential extension (H6) is chosen for a dependent binding but not used: inside the fragment the joint readers read, the choice always answers "simultaneous" (§2 F7). G8.4 follows.** Axioms: every generated and hand theorem of the step at most `propext`, `Quot.sound` (pinned).

## 1. Decisions, theorems and tests

| Item | Status | Evidence |
| --- | --- | --- |
| H1, H2 | Done for G8.1. A projection of a variable bound directly to `free`, as a field of a constructor, lifts to the owner's **open projection** `Prod.L.fstO`/`sndO`: it narrows the pair's sole constructor and returns the field hole under the decision. Lift, source extraction, goodness and legality are delivered together, with typing, keys and graph tests. | `Cleap/Std/ProdProj.lean`, `Cleap/Meta/Lift.lean` (`liftResultProj?`), `Cleap/Bridge/Extract.lean`, `Cleap/Bridge/G8Tests.lean` |
| H3 | Done. The result demands no field (`pqProj_L`: the choice at the pair root carries the field hole, the other field is never read); the source body derives an answer at a pair whose second field is undefined (`t2_partial`). | `G8Tests` |
| H9 | Kept: a projection anywhere else than a constructor field (the whole result `p.1`, an `=:=` operand) keeps P11's message verbatim. | `Cleap/Bridge/P11Surface.lean` (`gOut`, `gUnify`, unchanged) |
| C1 | Done: generated `pqProj.sourceA`, `graphSound`, `graphCovers`, `soundAt`, `coversAt`; axioms `propext`, `Quot.sound`. | `G8Tests` |
| T1 | Done: `(p.1, y)` and `(p.2, y)` at `p = (2, 7)` (`t1_fst`, `t1_snd`, covered `t1_covered`); a repeated field `(p.1, p.1)` (`pqRep`, generated end to end); both fields `(p.1, p.2)` (`pqBoth`, two choices on one ID: source theorem generated). | `G8Tests` |
| T2 | Done (`t2_partial`). | `G8Tests` |
| T5 | Done: generated in both orders (`mxA`: a number then the pair; `mxB`: the pair then a number; one private number; data `t5_A`, `t5_B` covered). `mxB`'s `graphSound` and `graphCovers` match a hand target (`graphSoundB`, `graphCoversB`, written as G5's): same statement at default transparency, equal library frontiers, no hand declaration in the generated proof, same axioms (`#compare_target`, pinned). | `G8Tests` |
| H4, C2 | Done (G8.2). One operand path: the emitter generates the mixed reader pair `GSAm`/`GCAm` for every atom guard, and R3's check always runs `postedTermsM`, the function the proof consumes. The specialisation lemma is `postedTermsM_none` (step G7): with no outer variable the mixed key side is V14's `postedTerms`. V11's `GSA`/`GCA` and V14's `GSAs`/`GCAs` keep their names and statements as corollaries (`Cleap/Bridge/PairEnvAtomMixed.lean`); their inductive proofs (`atom_reader`, `linVal_eq_sumRead`) are deleted. Generated statements, refusal texts and axioms do not move; only the reader label in `#logic_pair_source`'s message does (`(GSAm, GCAm; …)`). V14's cancellation tests (T3, the mutant that drops cancelled operands) and G7's `t5`, `t5m` pass unedited. | `Cleap/Meta/PairEnvEmit.lean`, `Cleap/Bridge/V14Tests.lean` |
| H5, C3 | Done (G8.3). Two private binders allocated independently: one realisation (`realises_privs`) composed from the two disjoint footprints (`merge [py₁, py₂]`, roots distinct and outside the interface, checked by `decide`), with `PubExt`'s three premises unchanged. Soundness `graphSound_of_readers_privs`, coverage `graphCovers_of_readers_ext₂`; generated for `two` (`let p := free; let y := free; let z := free; atom!(p.1 ≤ y + z) &> (y, z)`, `p` public), with a covered point `c3_point` at `p = (5, 0)`, result `(2, 3)`. | `Cleap/Bridge/GraphPrivs.lean`, `Cleap/Bridge/G8Privs.lean` |
| C4 | Done. (a) `real_free_free_env`: the joint readers' realisation of two `free` bindings is `extE` after `extE` (`rfl`). (b) `derives_two_lets` (two `Derives.let_iff`) and `simul_factors`: the simultaneous valuation is reached by two sequential `PubExt` steps, the second over the public environment extended by the first binder, which keeps the first binder's observation. | `GraphPrivs` |
| H6 | Partly delivered. The choice is a function of the source term (`privChoice`, tested by `decide`: independent `free` bindings → `simultaneous`, an alias or `succ y` → `sequential`, a binding reading only public binders → no dependence, three binders → `many`). The generator evaluates it before the readers. `simultaneous` is recorded with the route (`GraphRoute.joint m .simultaneous`, carried by E10's record) and in the long message. `sequential` is refused by name and records nothing: the joint readers read `free` bindings only (F7). | `GraphPrivs`, `Cleap/Bridge/GraphGenPair.lean` (`privChoiceOf`, `jointRoute?`), `Cleap/Bridge/GraphGen.lean` (`PrivExt`) |
| H7 | Kept: coverage for two private binders is its own realisation argument (`realises_privs`); A2's contradiction is not used. | `GraphPrivs` |
| H9 | Kept for a third private binder, by name (`three`). Fields of two pairs in one atom keep G7's refusal. | `G8Privs` |
| T3 | Done: G7's `t2` (public input kept, the observed private number changed) refuses the second step of the factoring, whose earlier reader is G5's whole environment `extE N.L [1] pubN` (`t3_second_step`). | `G8Privs` |
| T4 | Done: `dep` (`let z := succ y`) chooses `sequential`; `#logic_graph` refuses it by name, pinned. | `G8Privs` |
| Moved pin | `G7Tests.two` (two private unknowns), refused by step G7, is now read by the simultaneous extension; its `#logic_graph` pin moved from the refusal to the graph. | `Cleap/Bridge/G7Tests.lean` |
| Criterion 1 | Met for G8.1 and G8.3: `G8Client` imports only `Cleap.Bridge.GraphGenPair` and requests `pqProj`, `pqSnd`, `mxB`, `pqSwap`, `two`. | `Cleap/Bridge/G8Client.lean` |
| Criterion 2 | Met for G8.1 (pins). | — |

## 2. Findings

**F1. What the projection cost in each of H2's four deliveries.**
- *Lift*: a set of locals bound directly to `free` (`LiftState.freeVars`), a second owner list (`LiftOwner.resultProjections`) and one function (`liftResultProj?`) called for constructor fields. About 30 lines.
- *Source extraction*: one case, `Prod.fst e ↦ .fst e` (the source projection is already lazy). 6 lines.
- *Goodness*: one library rule at a hole (`fstO_hole_good`) and one compositional rule (`fstO_good`: the open projection is good wherever its argument is, which `fstP` is not, `fstP_result_not_good`); one line in the walker's list.
- *Legality*: one library rule at a hole (`fstO_hole_lg`), one line in the list.
- Beyond the four: typing (`fstO_hole_typed`), the alternatives bound (`fstO_hole_aw`), keys (`fstO_hole_keys`), each one rule and one line; the pair-source reader one choice step (`sem_sole_choice`, `FS.projO`, `FC.projO`, `noAtom_sole_choice`) and one case of `jmatch`. No generator needed a new walk: every rule is a lemma the existing walkers apply by head symbol.

**F2. Why not the structural projection, and why not `narrow i fstP`.** In a result the structural `fstP` leaves a field hole in no scope (`fstP_result_not_good`). Defining `fstO (hole i)` as `narrow i fstP` would reuse narrowing's rules, but their continuation premise (`∀ t, good t → good (fstP t)`) is false; the explicit choice `choice i [2] (fun _ => hole (.arg k i))` has unconditional rules. `narrow_fstP` records how the two agree on the one live alternative. The arity list `[2]` is the product's `TypeCode.sole` (`fstO_arity_sole`), the decision `preparePost` takes, so a post before or after the choice agrees with it.

**F3. The target identifies an undefined pair with `(⊥, ⊥)`.** Narrowing the sole constructor demands nothing, as the source's lazy projection does; over the graph's domain (total inputs) the two never differ. The source-level difference is visible only at a partial environment (T2).

**F4. Mixed inputs needed nothing new.** The joint route reads `mxA` and `mxB` with no change: the projected result is read by the same `FS.projO`. The hand target for `mxB` is G5's hand route with a second public binding and the open projection's rules. Its proofs reach the same library constants as the generated ones.

**F6. What one operand path cost (G8.2).** The emitter lost its three-way case split (one term, several fields, mixed) for the guard readers and the guard meaning: one form each. The single-term case keeps its specific refusals ("the posted atom reads the other field") ahead of R3, so no refusal text moved. Proof size per query is unchanged in kind: one application of `GSAm`/`GCAm`, with an `outer` table that is all `none` where no scalar binder is read (its `ho` premise is discharged by the same generated `cases` tactic).

**F7. Is dependence (H6) decidable from the term? Yes, syntactically, and inside the readable fragment it always answers "independent".** `privChoice` walks the leading `let`s: two adjacent bindings whose terms are literally `free` are independent; the first binding that is not `free` is a dependence when it reads a private binder (`readsBelow`). That test is decidable and sound (it never calls dependent bindings independent) but incomplete: it does not see a binding allocated under a guard on an earlier private value. Its reach is limited by the readers, not the test: the joint readers (`jointParts`) and their realisation type (`Real`: `free` and `failed` only) refuse every shared binding that is not `free`. So any two private bindings the route can read are independent, and a dependent one has no readers that a sequential extension could be sound from. A sound sequential form needs a binding kind for a lifted term over earlier binders (`Real.bound`) with `EnvReads` generalised, or a substitution lemma for `let` on `Tm` (Fable's ruling on H6). That is a step of its own (proposal P1).

**F8. What a third private binder needs.** The rule is not specific to two. `realises_privs` is one merge over a list of distinct roots, and the factoring is an induction on that list. A third binder needs (i) the realisation and `overPrivs` over a list of roots and values (`merge rs`, `upd` folded, distinctness as `rs.Nodup` and `rs` disjoint from the interface), (ii) `derives_two_lets` as `n` lets, and (iii) the generator's match on the number of private binders replaced by one application over the list. About the size of G8.3's library part. Nothing in the readers changes, because they already realise any number of `free` bindings. H9 keeps the refusal until that list form is asked for.

**F5. Other choices recorded.**
- The lift reads the open projection only as a constructor field (Fable's ruling: only `pqProj`'s refusal pin moves); the whole result `p.1` (`gOut`) and an `=:=` operand (`gUnify`) keep P11's refusal.
- `(p.2, p.1)` with every binder public (`pqSwap`) goes through G4's route with its readable `graph_iff`; P11's `gSwap`, which opened the pair with `match`, is still refused by `source%`.
- A projection in a result whose pair no atom constrains (`pqNoAt`) gets all its evidence; `#logic_pair_source` refuses its atom (on a number only) with the message it gave before.
- `ProdDiamond`'s count of the owner's constants moves from 213 to 240 (the open projections and their rules, all in the owner's modules).

## 3. Proposals

- **P1 (H6).** Sequential extension for a dependent private binding. Add a realisation of a binding by a lifted term over earlier binders, generalise `EnvReads`, and replace `privChoice`'s refusal with the sequential rule (`simul_factors`'s second step is its shape). F7.
- **P2 (H9).** Private binders as a list (F8), once a query needs three.

More may follow with G8.4.
