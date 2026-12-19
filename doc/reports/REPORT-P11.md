# Report: step P11 (the milestone: a generated query with a constrained pair result)

19 December 2026 · brief: `doc/TASK-P11.md` · design: `doc/DESIGN.md` D10, D36, D40, D41, L15, L17, L19, L22, Q24, Q26, Q27 · code: `Cleap/Std/ProdProj.lean`, `Cleap/Std/ProdLegal.lean`, `Cleap/Std/ProdProjSem.lean`, `Cleap/Bridge/CoverJoint.lean` (new), `Cleap/Std/ProdBranch.lean`, `Cleap/Std/ProdGen.lean`, `Cleap/Std/Prod.lean`, `KicsLean/AtomGuard.lean`, `Cleap/Bridge/Extract.lean` (the reader), `Cleap/Meta/{Connect,Lift,Goodness,Typing,Alts,Keys,Legal,Evidence,ParamEvidence,Inventory}.lean`, `scripts/check-owner-imports.sh`, `scripts/check-classical.sh`, the inventory · tests: `Cleap/Bridge/P11Query.lean`, `P11Alias.lean`, `P11Mutants.lean`, `P11Surface.lean`, `P11Client.lean` (new), `Cleap/Bridge/AuditAll.lean` and the re-pins of F9 · trace: `doc/TRACE.md` §96 · review during the step: Fable (rulings 1, 2, 2b; /mnt/project-files/p11/)

**Status: P11.0 to P11.5 complete; P11.6 not met (stopped in the brief's order).**

> **The query a user writes is lifted, generated, certified, sound and covered, and every claim is one application of a universal theorem; but one theorem underneath is still by hand.** `qa` (`let p : N × N := free; atom!(1 ≤ p.1) &> p`) lifts as written. Its context, typing, goodness, bound, order, key consistency and legality are generated. Certification, soundness and coverage are each one application of a universal theorem (`Certified.of_good_typed`, `SourceSound.of_sourceLevelA`, and the new `Covered.of_sourceLevelA`), and coverage is universal: every `(k, j)` with `k ≥ 1`. **What is by hand is the joint source theorem `qa_sourceA`** (and its characterisation of the reader's term), because step V9's emitter refuses the query. M1 ("no lemma about the query by hand") is therefore not met; the gap is named in G1 and I7.

No claim statement changed. Nothing renamed. `doc/DESIGN.md` not edited.

**Notice (Fable's ruling 2b).** Ruling 1 said to keep `source%` unextended and give the query a supplied specification with a view. That was withdrawn: `ViewLaws` needs the reader's term (`registerView` checks the view's reader against `source% q`), so a supplied specification for a query without a reading cannot be registered. The reader was extended instead (F3). Proposal 1 asks the design to record this.

## 1. Criteria and theorems

| Item | Status | Evidence |
| --- | --- | --- |
| G1 (P11.0) | Done, pinned. Form A lifts and reads; the projection is an atom operand only (outside an operand, as a `=:=` operand, of a non-variable: refused by the lifter, one message); a projection of a run-time choice lifts without goodness; B and C narrow the pair, D builds it from two numbers (different programs); the reader refuses a pair `match` whose body does not first inspect a field; `#logic_pair_source` refuses the query (the gap); the control (atom equality) | `P11Surface.lean`; `qa_reads` (`P11Query.lean`) |
| G2 (P11.1) | Done. `LegalProbe (Prod.L α β)` over legal field types: the legality shape `Prod.L.LG` (mk, choice, fail, hole in scope, guard with `AtomLegal`, bind, cut), `instLegalShape`, the probe through non-refusal (S10's class); generator legality for pair results and projection holes | `Cleap/Std/ProdLegal.lean`; `Cleap/Meta/Legal.lean`; `qa.legal` |
| G3 (P11.2) | Done. `qa_certified := Certified.of_good_typed qa.good qa.typed` (generated premises); M3: `qa_witnessed`, one valuation per witnessed entry that holds for the branch, gives the pair hole the instance, meets the certificate, decodes both fields from the same valuation (`hole_fields`), first field `≥ 1` | `P11Query.lean`; `Cleap/Std/ProdProjSem.lean` |
| I1 | Done. Round 1 of the default schedule: one candidate at the opened pair with `p.0 ≥ 1` posted (`i1_round`); with a solver proposing `p.0 = 3`, the valuation `p = (3, 0)` holds, meets the certificate and is the instance (`i1_three_zero`); every such valuation has first field 3 (`i1_first`) | `P11Query.lean` |
| G4 (P11.3) | Done. `qa_covered := Covered.of_sourceLevelA …` at the default schedule, every observation; in the user's terms `qa_covers k j` for `1 ≤ k` and every `j`; `qa_excludes j` (no `(0, j)`). Coverage was not "generated from `q.source`" (F4) | `P11Query.lean`; `Cleap/Bridge/CoverJoint.lean` |
| G5 (P11.4) | Done. M6 (match-opened alias, Fable's ruling 2): reads; joint source theorem by hand; certified, sound, covered; `m6_covers_diag` (every `(k, k)`, `k ≥ 1`), `m6_excludes` (every off-diagonal pair and `(0, 0)`), two statements | `P11Alias.lean` |
| G6 | Done. M7: round 3 has one candidate; the map holds the alias and the opened pair; keys `_3`, `_1` distinct; raw columns the two fields, canonical columns **one**; the witness `[2, 2]`, both raw entries equal | `m7_rounds`, `m7_decisions`, `m7_keys`, `m7_columns`, `m7_witness` |
| G7 | Done, three statements apart. `m8_empty` (the source observes nothing); `m8_sound` (source soundness, from `m8_noValue`: no valuation gives a value); `m8_none_witnessed` (no candidate of any round witnessed, at every schedule). `m8_rounds`: rounds 0 to 2 cut by the node budget and not exhaustive, rounds 3 and 4 empty and exhaustive. No coverage registered for M8 | `P11Alias.lean` |
| I2 | Done. `i2_unsound : ¬ SourceSound i2.ctx (source% qa) scalarView i2.L`, with `(0, 1)` named (`i2_candidate`) | `P11Mutants.lean` |
| I3 | Done, apart. `i3_covers_qa : Covered i3.ctx defaultSchedule (source% qa) scalarView i3.L` (survives) and `i3_unsound` with `(0, 0)` named. Registering I3's coverage against `qa`'s term is refused (pinned) | `P11Mutants.lean` |
| I4 | Done. The default schedule without nodes: at rounds 3 and 4 (exhaustive at the default schedule) no candidate, cut by the budget, not exhaustive (`i4_starved`) | `P11Alias.lean` |
| I5 (P11.5) | Done. `P11Client.lean` imports the library and the owner only, declares the query again; the read term and every generated name have the same types, stated in full; certification the same one application | `P11Client.lean` |
| I6 | Done. The five new test modules are in the inventory (examples); `AuditAll` imports them; `lake exe coverage`: every generated name visited | `Audit/Inventory.lean`, `AuditAll.lean` |
| I7 | **Partly.** The record of `qa` is pinned: three directions apart, schedule `defaultSchedule`, closer `Linear.intervalCloser`, each claim's facts named. It lists hand evidence for the query (`qa_sourceA` and what it rests on): "no hand evidence" is not met before P11.6 | `#logic_record qa` (`P11Query.lean`) |
| G8 (P11.6) | **Not met.** See F8 | — |
| Checks | `lake build --wfail`, `lake test`, `lake exe inventory`, `lake exe coverage`, `check-forbidden`, `check-classical`, `check-compat`, `check-source-deps`, `check-owner-imports`, `test-checks` | CI |

Every new theorem's axioms are `propext` and `Quot.sound` (pinned at the end of each new module).

## 2. Design findings

**F1. P11.0's list, and what each refusal cost.** Before the step, form A was refused by the lifter at `Prod.fst` (a rigid call to a function with no lift). The changes, each the smallest that lifted a refusal (Fable's ruling 1):
- the owner's structural projections `Prod.L.fstP` / `sndP` (`ProdProj`: a hole `i` goes to the hole at `.arg k i`, `mk x y` to the field, choice and guard pushed through) and the lifter mapping `Prod.fst` / `Prod.snd` of a local of owned product type, inside an `atom!` operand only, through a new `LiftOwner.projections` field (`Connect`, `Lift`); elsewhere the lifter refuses with one message (G1);
- `OpsGoodS.hole` in `KicsLean/AtomGuard.lean`, a constructor for an operand that is a hole, with no scope premise, and `OpsGoodS.mono`. **`OpsGoodS.good` was removed**: with the hole case it is false (a hole operand is not `Good` at an empty scope). Nothing else used it. A runtime edit outside the brief's list, approved by ruling 1;
- the walks rewrite projection holes with `liftUnfold` (`fstP_hole` generically, never per query) and accept a pair result where they accepted a number (`Goodness`, `Typing`, `Alts`, `Keys`, `Evidence`, `ParamEvidence`, `Legal`); `ProdGen.hole_keys` for key consistency;
- for the match-opened alias (M6 to M8): the typing and bound walks now accept a pair result at a `match` site (`isProdTable`, `hasAlts`); keys and legality at a pair `match` site are **not** generated (F6).

**F2. The alias needs the pair opened; the user writes `match` (Fable's ruling 2).** A field alias is a binding between two fields, so the pair must be opened (D10). `p.1 =:= p.2` is refused (G1), and building "unify prepares operand paths as `preparePost` does" would change D10. M6 to M8 are written `match p with | (a, b) => atom!(1 ≤ a) &> (a =:= b) &> (a, b)`. A decision card asked Tim whether this is acceptable; the default (match-opened) was carried on. The control, atom equality, shows why the alias matters: two columns and an equation, no alias decision (`gEq_round3`); with `p.1 ≤ 0` added, the interval closer leaves the leaf **undecided at every round it runs** (`gEq8_rounds`), where M8's alias gives one column and a closed, exhaustive round (`m8_rounds`). Evidence for D40.

**F3. The reader was extended twice (Fable's ruling 2b).** (a) A projection atom operand (`Prod.fst` / `snd` of a binder, or a field pattern variable of a `match`) is read as a local `let_ (fst (var p))` around the atom only, one per distinct field, outermost first. (b) `headDemands` accepts an `ensure` whose condition is an atom on a field of the scrutinee, so a pair `match` whose body begins with such an atom reads as a `let`. No existing read term changed (every pin that reads a term is unchanged; `S10Surface`'s `i7_fst` now lifts and its refusal pin was replaced, F9). The read terms of `qa` and M6 to M8 are pinned by `rfl`.

**F4. What coverage needed.** Not a generated `q.source`. It needed: the joint source theorem by hand (`qa_sourceA`, from a characterisation of the reader's term `qaS_obs` and of the program's joint meaning `qa_semA`); the owner's joint meaning for pairs (`JointSem`, `LawfulJoint` for `Prod.L`, now instances in `ProdBranch`); the pair hole's meaning (`ProdProjSem`: `hole_semA_iff`, `hole_fields`); and one new bridge theorem, `Covered.of_sourceLevelA` (`CoverJoint`): from the generated order, goodness, typing, key consistency, legality and bound, and the joint source theorem, coverage of every observation at any schedule with resource and leaf progress. It is universal: M6 and I3 use it unchanged.

**F5. Cut against absence; the valuation agrees.** A round cut by the node budget has no candidate and is not exhaustive (`m8_rounds` rounds 0 to 2; `i4_starved`): the record reports a cut, and no theorem reads absence from it. Absence is the source statement (`m8_empty`) and the certified statement (`m8_none_witnessed`), stated apart. At every witnessed entry, the pair hole and its two field holes are read from one valuation (`hole_fields`, M3), and the certificate's model is on the raw columns (`i1_first`).

**F6. What a user still writes, and why.** For `qa`: the joint source theorem and its two characterisations (forced by `#logic_pair_source`'s refusal, pinned), and three one-line claim declarations. For M6 to M8 in addition: key consistency and legality at the pair `match` site, by hand (`m6_keyCons`, `m6_legal`): the keys walk has no key lemmas for a `Prod.L` scrutinee, and the legality walk has no congruence lemma for `Prod.L.narrow`, which needs a type code that `LG.hole` does not carry. For the mutants nothing is generated beyond the walks (I2, I3 are plain theorems by design).

**F7. The V9 emitter, for P11.6.** To generate `qa_sourceA`, `#logic_pair_source` needs: a free pair realised as a binding of its root (V9 F7), the atom case of the guard rule at the joint meaning (V9 P5), the read node `let_ (fst (var p)) (atom …)` inside a guard condition treated as one node, and a variable result (not a pair built from fields). The first two are theory, not emitter work.

**F8. P11.6 not met.** G8 (`q.correct` through the claims generator from a generated source theorem) needs F7. `qa`'s correctness is assembled (`Correct.of_claims`, shown in the record), but from a hand source theorem. Stopped in the brief's order.

**F9. Changed pins.** From the new generated evidence (projection lemmas, pair-result walks), the owner's two new instances (`JointSem`, `LawfulJoint`), and the reader extension:
- Audit summaries, generated proofs only: `AtomPairedGen`, `PairSourceGen`, `PairSourceNest`, `SortedAnswers`, and the global `AuditAll` (the five P11 modules added to its imports; 2056 → 2115 declarations, 6741 → 7006 proofs, all pass). `lake exe coverage`: 9121 generated names, all visited.
- `E4Boundary` (C8): visited counts grow (old 11224 → 11587, new 14074 → 14436); still no well-founded recursion.
- Step E5's owner scan (`E5OwnerScan` 60 → 62 and 59 → 61, `E5Registration` 57 → 61, `E5RogueInstance` 27 → 29): more instances on the owned product lift (`JointSem`, `LawfulJoint`, and the P11.1 legality instances), still none outside the owner. `E5Registration` imports `Cleap.Bridge.CoverJoint` (J3 enumerates every bridge library module; it adds no command).
- `S5Evidence`: `dup` (a function with a pair result) is now typed (`dup.L.typed`); it was pinned as "no typing lemmas".
- `ProdDiamond`: the owner's module list gains `ProdProj`, `ProdLegal`.
- `S10Surface`: `i7_fst` lifts now (its refusal pin removed); `i7_matchQ`'s message names its callee.

## 3. Proposals (for the next design round; `doc/DESIGN.md` not edited)

1. **D41, M5:** a supplied specification needs the reader's term (`ViewLaws`); record that a query without a reading can only be measured once the reader reads it, or state view laws without the reader's term (ruling 2b notice).
2. **D10:** "unify prepares operand paths as `preparePost` does", so that `p.1 =:= p.2` aliases the fields of an unopened pair (F2), as a later step.
3. **Generator:** keys and legality at a pair `match` site: key lemmas for a `Prod.L` scrutinee, and `Prod.L.narrow_lg` (needs `LG.hole` with a type code) (F6).
4. **V9 emitter and theory:** the four items of F7, then P11.6.
5. **Q24:** `OpsGoodS.good` is false once operands may be holes; record `OpsGoodS.hole` (F1).
