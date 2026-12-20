# Report: step G8 (a projection in a result; two private binders at once)

20 December 2026 · brief: `doc/TASK-G8.md` · design: `doc/DESIGN.md` D34, D41 (not edited) · plan: Fable's ruling on G8 (option A, the owner's open projection; no escalation) · trace: `doc/trace/G8.md` (TRACE G8)

**Status: G8.1 done (PR 253), G8.2 done (this PR). G8.3, G8.4 follow in later PRs; this report grows with them.** Axioms: every generated and hand theorem of the step at most `propext`, `Quot.sound` (pinned).

## 1. Decisions, theorems and tests

| Item | Status | Evidence |
| --- | --- | --- |
| H1, H2 | Done for G8.1. A projection of a variable bound directly to `free`, as a field of a constructor, lifts to the owner's **open projection** `Prod.L.fstO`/`sndO`: it narrows the pair's sole constructor and returns the field hole under the decision. Lift, source extraction, goodness and legality are delivered together, with typing, keys and graph tests. | `Cleap/Std/ProdProj.lean`, `Cleap/Meta/Lift.lean` (`liftResultProj?`), `Cleap/Bridge/Extract.lean`, `Cleap/Bridge/G8Tests.lean` |
| H3 | Done. The result demands no field (`pqProj_L`: the choice at the pair root carries the field hole, the other field is never read); the source body derives an answer at a pair whose second field is undefined (`t2_partial`). | `G8Tests` |
| H9 | Kept: a projection anywhere else than a constructor field (the whole result `p.1`, an `=:=` operand) keeps P11's message verbatim. | `Cleap/Bridge/P11Surface.lean` (`gOut`, `gUnify`, unchanged) |
| C1 | Done: generated `pqProj.sourceA`, `graphSound`, `graphCovers`, `soundAt`, `coversAt`; axioms `propext`, `Quot.sound`. | `G8Tests` |
| T1 | Done: `(p.1, y)` and `(p.2, y)` at `p = (2, 7)` (`t1_fst`, `t1_snd`, covered `t1_covered`); a repeated field `(p.1, p.1)` (`pqRep`, generated end to end); both fields `(p.1, p.2)` (`pqBoth`, two choices on one ID: source theorem generated). | `G8Tests` |
| T2 | Done (`t2_partial`). | `G8Tests` |
| T5 | Generated in both orders (`mxA`: a number then the pair; `mxB`: the pair then a number; one private number; data `t5_A`, `t5_B` covered). The hand target for one order is not written yet (§2 F4). | `G8Tests` |
| H4, C2 | Done (G8.2). One operand path: the emitter generates the mixed reader pair `GSAm`/`GCAm` for every atom guard, and R3's check always runs `postedTermsM`, the function the proof consumes. The specialisation lemma is `postedTermsM_none` (step G7): with no outer variable the mixed key side is V14's `postedTerms`. V11's `GSA`/`GCA` and V14's `GSAs`/`GCAs` keep their names and statements as corollaries (`Cleap/Bridge/PairEnvAtomMixed.lean`); their inductive proofs (`atom_reader`, `linVal_eq_sumRead`) are deleted. Generated statements, refusal texts and axioms do not move; only the reader label in `#logic_pair_source`'s message does (`(GSAm, GCAm; …)`). V14's cancellation tests (T3, the mutant that drops cancelled operands) and G7's `t5`, `t5m` pass unedited. | `Cleap/Meta/PairEnvEmit.lean`, `Cleap/Bridge/V14Tests.lean` |
| Criterion 1 | Met for G8.1: `G8Client` imports only `Cleap.Bridge.GraphGenPair` and requests `pqProj`, `pqSnd`, `mxB`, `pqSwap`. | `Cleap/Bridge/G8Client.lean` |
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

**F4. Mixed inputs: generated, the hand target pending.** The joint route needed nothing new for `mxA`/`mxB`: the projected result is read by the same `FS.projO`. A hand route for one order (G6Mixed's readers with G5Pair's extension) is left for a later PR of this step.

**F6. What one operand path cost (G8.2).** The emitter lost its three-way case split (one term, several fields, mixed) for the guard readers and the guard meaning: one form each. The single-term case keeps its specific refusals ("the posted atom reads the other field") ahead of R3, so no refusal text moved. Proof size per query is unchanged in kind: one application of `GSAm`/`GCAm`, with an `outer` table that is all `none` where no scalar binder is read (its `ho` premise is discharged by the same generated `cases` tactic).

**F5. Other choices recorded.**
- The lift reads the open projection only as a constructor field (Fable's ruling: only `pqProj`'s refusal pin moves); the whole result `p.1` (`gOut`) and an `=:=` operand (`gUnify`) keep P11's refusal.
- `(p.2, p.1)` with every binder public (`pqSwap`) goes through G4's route with its readable `graph_iff`; P11's `gSwap`, which opened the pair with `match`, is still refused by `source%`.
- A projection in a result whose pair no atom constrains (`pqNoAt`) gets all its evidence; `#logic_pair_source` refuses its atom (on a number only) with the message it gave before.
- `ProdDiamond`'s count of the owner's constants moves from 213 to 240 (the open projections and their rules, all in the owner's modules).

## 3. Proposals

To follow with G8.2–G8.4.
