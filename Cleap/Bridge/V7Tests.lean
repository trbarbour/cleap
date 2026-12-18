import Cleap.Bridge.CaseRecTests

/-!
# Step V7.1, V7.2: the emitter for a recursive scrutinee (doc/TASK-V7.md)

`#logic_pairing` dispatches a case whose branches or scrutinee recur on whether the scrutinee's
family depends on the fuel (W1): `CmpF.caseF` where it doesn't, `CmpF.caseRec` where it does, with
every premise of the second rule generated (W2) or the first that fails named (W3).

* **L1** `caseHaz` (step V6's hazard example): both halves, and `caseHaz.correct` through the
  claims generator.
* **M1** The hazard theorem `caseHaz_hazard` still holds; the generated proof applies
  `CmpF.caseRec`, which raises the scrutinee and the branch together, at one fuel.
* **L2** A free variable shared by the scrutinee and the selected branch: every joint answer reads
  the branch over the same unknown that the scrutinee read (the diagonal of the sharing).
* **L3** A zero branch that fails, under a recursive scrutinee: every joint answer comes from the
  successor branch.
* **L4** A recursive-scrutinee case nested in a recursion's argument (`CmpF.letF` over
  `CmpF.caseRec`).
* **M2** Soundness alone where completeness is refused for a real reason, at the meta level (W6):
  no query of the reader's fragment is refused by completeness alone any more (REPORT-V7).
* **M3** A recursive scrutinee whose recursion allocates in its step: refused by name.
-/

open Cleap.Source (Tm Val)
open KicsLean (Valuation Coherent)
open Cleap.Tests (N)
open Cleap.Tests.N
open Cleap.Bridge.PVal (pval caseL pval_caseL pval_iff)
open Cleap.Bridge.PairRecGen (addR)
open Cleap.Bridge.AtomPairedGen (hl)

namespace Cleap.Bridge.V7Tests

/-! ## L1, M1: `caseHaz` generated -/

/--
info: Cleap.Bridge.CaseRecTests.caseHaz.cmpF: 22 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×5, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.CaseRec.CmpF.caseRec ×1, Cleap.Bridge.PairRec.CmpF.recNat ×1, Cleap.Bridge.PairComplete.Cmp.var ×4, Cleap.Bridge.PairRecGen.CmpF.succ ×1, Cleap.Bridge.PairComplete.Supp.succ ×2, KicsLean.N.L.Approx.succ ×2, Cleap.Bridge.PairGenRules.recL_mono_all ×1, Cleap.Bridge.PairRec.Supp.recL ×1, Cleap.Bridge.PairComplete.Cmp.nzero ×1
Cleap.Bridge.CaseRecTests.caseHaz.snd: 10 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.case ×1, Cleap.Bridge.PairRec.Snd.recNat ×1, Cleap.Bridge.PairSound.Snd.var ×4, Cleap.Bridge.PairSound.Snd.succ ×1, Cleap.Bridge.PairSound.Snd.nzero ×1
reference forms: [Cleap.Tests.Constraints.add.toRef_rec, Cleap.Bridge.CaseRecTests.caseHaz.M1.toRef_case]
-/
#guard_msgs in
#logic_pairing Cleap.Bridge.CaseRecTests.caseHaz

/--
info: #logic_claims Cleap.Bridge.CaseRecTests.caseHaz:
  correct: Cleap.Bridge.CaseRecTests.caseHaz.correct
  certified: Cleap.Bridge.CaseRecTests.caseHaz.certified, registered
  sound: Cleap.Bridge.CaseRecTests.caseHaz.sound, registered
  covered: Cleap.Bridge.CaseRecTests.caseHaz.covered, registered
-/
#guard_msgs in
#logic_claims Cleap.Bridge.CaseRecTests.caseHaz

/-- **L1.** The generated correctness claim of `caseHaz`. -/
example : Cleap.Bridge.Correct Cleap.Bridge.CaseRecTests.caseHaz.ctx Cleap.Bridge.defaultSchedule
    (source% Cleap.Bridge.CaseRecTests.caseHaz) Cleap.Bridge.scalarView
    Cleap.Bridge.CaseRecTests.caseHaz.L :=
  Cleap.Bridge.CaseRecTests.caseHaz.correct

/-- **M1.** The hazard is still a theorem: the predecessor selected at fuel 1 reads `⊥` where the
one at fuel 2 reads `1`. The generated `caseHaz.cmpF` is one application of `CmpF.caseRec`, which
compares the selected predecessors along the scrutinee's refinement (`csel_approx_succ`) instead
of keeping the first. -/
example := @Cleap.Bridge.CaseRecTests.caseHaz_hazard

/-! ## L2: a free variable shared by the scrutinee and the branch -/

/-- `x + x` as the scrutinee; the successor branch reads `x` again, beside the predecessor. -/
@[logic] def shareHaz : N :=
  let x : N := free
  match Cleap.Tests.Constraints.add x x with
  | .zero => N.zero
  | .succ p => Cleap.Tests.Constraints.add x p

/--
info: Cleap.Bridge.V7Tests.shareHaz.cmpF: 31 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×6, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.CaseRec.CmpF.caseRec ×1, Cleap.Bridge.PairRec.CmpF.recNat ×2, Cleap.Bridge.PairComplete.Cmp.var ×6, Cleap.Bridge.PairRecGen.CmpF.succ ×2, Cleap.Bridge.PairComplete.Supp.succ ×3, KicsLean.N.L.Approx.succ ×4, Cleap.Bridge.PairGenRules.recL_mono_all ×2, Cleap.Bridge.PairRec.Supp.recL ×1, Cleap.Bridge.PairComplete.Cmp.nzero ×1
Cleap.Bridge.V7Tests.shareHaz.snd: 14 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.case ×1, Cleap.Bridge.PairRec.Snd.recNat ×2, Cleap.Bridge.PairSound.Snd.var ×6, Cleap.Bridge.PairSound.Snd.succ ×2, Cleap.Bridge.PairSound.Snd.nzero ×1
reference forms: [Cleap.Tests.Constraints.add.toRef_rec, Cleap.Bridge.V7Tests.shareHaz.M1.toRef_case]
-/
#guard_msgs in
#logic_pairing shareHaz

/--
info: #logic_claims Cleap.Bridge.V7Tests.shareHaz:
  correct: Cleap.Bridge.V7Tests.shareHaz.correct
  certified: Cleap.Bridge.V7Tests.shareHaz.certified, registered
  sound: Cleap.Bridge.V7Tests.shareHaz.sound, registered
  covered: Cleap.Bridge.V7Tests.shareHaz.covered, registered
-/
#guard_msgs in
#logic_claims shareHaz

/-- **L2.** Every joint answer is read under one coherent assignment `σ`: either the scrutinee
`x + x` reads zero and the answer is `0`, or the scrutinee is the successor of some `p` and the
answer is `x + p` over the same unknown `x`. The scrutinee and the branch read one decision for
`x`, never two (the diagonal of the sharing). -/
theorem shareHaz_diagonal {b : Nat}
    (h : KicsLean.answersA shareHaz.ctx (fun n s => (shareHaz.L n s).toRef) b) :
    ∃ n σ, Coherent σ ∧
      ((pval σ (addR n (hl 0) (hl 0)) = .nzero ∧ b = 0) ∨
       ∃ p, pval σ (addR n (hl 0) (hl 0)) = .succ (pval σ p) ∧
         pval σ (addR n (hl 0) p) = Val.ofNat b) := by
  obtain ⟨n, σ, hσ, -, hb⟩ := h
  have hb' : pval σ (caseL n .zero (fun p => addR n (hl 0) p) (addR n (hl 0) (hl 0))) =
      Val.ofNat b := by
    rw [show caseL n .zero (fun p => addR n (hl 0) p) (addR n (hl 0) (hl 0)) = shareHaz.T n
      from rfl, ← shareHaz.toRef_eq]
    exact (pval_iff σ _ b).mp hb
  rcases pval_caseL hσ .zero (fun p => addR n (hl 0) p) (addR n (hl 0) (hl 0)) n with
    e | ⟨hz, e⟩ | ⟨p, hp, e⟩
  · rw [e] at hb'; cases b <;> exact nomatch hb'
  · rw [e] at hb'
    refine ⟨n, σ, hσ, .inl ⟨hz, ?_⟩⟩
    cases b
    · rfl
    · exact nomatch hb'
  · exact ⟨n, σ, hσ, .inr ⟨p, hp, e ▸ hb'⟩⟩

/-- The diagonal is reached: `x = 1` makes the scrutinee `2 = 1 + 1` and answers `x + 1 = 2`. -/
theorem shareHaz_answers_two :
    KicsLean.answersA shareHaz.ctx (fun n s => (shareHaz.L n s).toRef) 2 :=
  ⟨3, Cleap.Tests.AtomSurface.val (Cleap.Bridge.PairComplete.upd
      (fun _ => Cleap.Tests.AtomSurface.gn 0) [0] (Cleap.Tests.AtomSurface.gn 1)),
    Cleap.Bridge.AtomPaired.coherent_val _,
    Cleap.Bridge.PairComplete.wellTyped_val ((Cleap.Bridge.PairComplete.rootsOK_zero
      (by natOnly_tac shareHaz.ctx shareHaz.ctxR)).upd_data rfl _),
    by decide +kernel⟩

/-! ## L3: a failing zero branch under a recursive scrutinee -/

/-- The zero branch fails; the successor branch returns the predecessor. -/
@[logic] def failHaz : N :=
  let x : N := free
  match Cleap.Tests.Constraints.add x x with
  | .zero => failed
  | .succ p => p

/--
info: Cleap.Bridge.V7Tests.failHaz.cmpF: 22 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×5, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.CaseRec.CmpF.caseRec ×1, Cleap.Bridge.PairRec.CmpF.recNat ×1, Cleap.Bridge.PairComplete.Cmp.var ×4, Cleap.Bridge.PairRecGen.CmpF.succ ×1, Cleap.Bridge.PairComplete.Supp.succ ×2, KicsLean.N.L.Approx.succ ×2, Cleap.Bridge.PairGenRules.recL_mono_all ×1, Cleap.Bridge.PairRec.Supp.recL ×1, Cleap.Bridge.PairComplete.Cmp.failed ×1
Cleap.Bridge.V7Tests.failHaz.snd: 10 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.case ×1, Cleap.Bridge.PairRec.Snd.recNat ×1, Cleap.Bridge.PairSound.Snd.var ×4, Cleap.Bridge.PairSound.Snd.succ ×1, Cleap.Bridge.PairSound.Snd.failed ×1
reference forms: [Cleap.Tests.Constraints.add.toRef_rec, Cleap.Bridge.V7Tests.failHaz.M1.toRef_case]
-/
#guard_msgs in
#logic_pairing failHaz

/--
info: #logic_claims Cleap.Bridge.V7Tests.failHaz:
  correct: Cleap.Bridge.V7Tests.failHaz.correct
  certified: Cleap.Bridge.V7Tests.failHaz.certified, registered
  sound: Cleap.Bridge.V7Tests.failHaz.sound, registered
  covered: Cleap.Bridge.V7Tests.failHaz.covered, registered
-/
#guard_msgs in
#logic_claims failHaz

/-- **L3.** Every joint answer comes from the successor branch: under one coherent assignment the
scrutinee `x + x` is the successor of some `p`, and the answer is `p`'s value. -/
theorem failHaz_obs_succ {b : Nat}
    (h : KicsLean.answersA failHaz.ctx (fun n s => (failHaz.L n s).toRef) b) :
    ∃ n σ p, Coherent σ ∧ pval σ (addR n (hl 0) (hl 0)) = .succ (pval σ p) ∧
      pval σ p = Val.ofNat b := by
  obtain ⟨n, σ, hσ, -, hb⟩ := h
  have hb' : pval σ (caseL n .fail (fun p => p) (addR n (hl 0) (hl 0))) = Val.ofNat b := by
    rw [show caseL n .fail (fun p => p) (addR n (hl 0) (hl 0)) = failHaz.T n from rfl,
      ← failHaz.toRef_eq]
    exact (pval_iff σ _ b).mp hb
  rcases pval_caseL hσ .fail (fun p => p) (addR n (hl 0) (hl 0)) n with e | ⟨-, e⟩ | ⟨p, hp, e⟩
  · rw [e] at hb'; cases b <;> exact nomatch hb'
  · rw [e] at hb'; cases b <;> exact nomatch hb'
  · exact ⟨n, σ, p, hσ, hp, e ▸ hb'⟩

/-! ## L4: a recursive-scrutinee case nested in a recursion's argument -/

/-- The reader binds the argument by `let`; its target depends on the fuel (`CmpF.letF`), and the
bound term is a case whose scrutinee recurs (`CmpF.caseRec`). -/
@[logic] def nestArg : N :=
  let x : N := free
  Cleap.Tests.Constraints.add (match Cleap.Tests.Constraints.add x x with
    | .zero => N.zero
    | .succ p => p) x

/--
info: Cleap.Bridge.V7Tests.nestArg.cmpF: 42 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×7, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairLetF.CmpF.letF ×1, Cleap.Bridge.CaseRec.CmpF.caseRec ×1, Cleap.Bridge.PairRec.CmpF.recNat ×2, Cleap.Bridge.PairComplete.Cmp.var ×7, Cleap.Bridge.PairRecGen.CmpF.succ ×2, Cleap.Bridge.PairComplete.Supp.succ ×4, KicsLean.N.L.Approx.succ ×5, Cleap.Bridge.PairGenRules.recL_mono_all ×3, Cleap.Bridge.PairRec.Supp.recL ×2, Cleap.Bridge.PairComplete.Cmp.nzero ×1, Cleap.Bridge.PairComplete.Supp.caseL ×1, Cleap.Bridge.PairComplete.Supp.zero ×1, Cleap.Bridge.PairLetF.LetCmp.of_mono ×1, Cleap.Bridge.CaseRec.caseL_mono_all ×1
Cleap.Bridge.V7Tests.nestArg.snd: 16 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.case ×1, Cleap.Bridge.PairRec.Snd.recNat ×2, Cleap.Bridge.PairSound.Snd.var ×7, Cleap.Bridge.PairSound.Snd.succ ×2, Cleap.Bridge.PairSound.Snd.nzero ×1
reference forms: [Cleap.Tests.Constraints.add.toRef_rec, Cleap.Bridge.V7Tests.nestArg.M1.toRef_case]
-/
#guard_msgs in
#logic_pairing nestArg

/--
info: #logic_claims Cleap.Bridge.V7Tests.nestArg:
  correct: Cleap.Bridge.V7Tests.nestArg.correct
  certified: Cleap.Bridge.V7Tests.nestArg.certified, registered
  sound: Cleap.Bridge.V7Tests.nestArg.sound, registered
  covered: Cleap.Bridge.V7Tests.nestArg.covered, registered
-/
#guard_msgs in
#logic_claims nestArg

/-! ## M2: soundness alone, completeness refused for its own reason (W6) -/

/-- The query `nestQ`, read by the reader with its inner recursion bound by `let`. -/
@[logic] def nestQ : N :=
  let x : N := free
  Cleap.Tests.Constraints.add (Cleap.Tests.Constraints.add x x) x

/-- The same program's term with the inner recursion as the outer one's scrutinee, not bound: a
term the reader never produces. -/
def nestSrc : Tm [] .nat :=
  .let_ .free (.recNat (.recNat (.var .here) (.var .here) (.succ (.var .here))) (.var .here)
    (.succ (.var .here)))

-- **M2.** Against `nestSrc`, the shared translation succeeds and the soundness half is emitted;
-- the completeness half is refused by its own rule's reason (`CmpF.recNat` completes the scrutinee
-- at one fuel). The emitters take a translated term, so no hook is needed.
/--
info: emitted: Cleap.Bridge.V7Tests.nestQ.snd
---
info: completeness refused: #logic_pairing: a recursion at [1] whose scrutinee's target depends on the fuel
-/
#guard_msgs in
run_meta do
  let q := `Cleap.Bridge.V7Tests.nestQ
  let some src := (← Lean.getConstInfo `Cleap.Bridge.V7Tests.nestSrc).value? | throwError "no value"
  let target ← Cleap.Meta.PairGen.prepare q src
  let (s, _) ← Cleap.Meta.PairGen.emitSndHalf q src target
  Lean.logInfo m!"emitted: {s}"
  try
    let (c, _) ← Cleap.Meta.PairGen.emitCmpFHalf q src target
    Lean.logInfo m!"emitted: {c}"
  catch e => Lean.logInfo m!"completeness refused: {e.toMessageData}"

/-! ## M3: a recursion that allocates in its step -/

/-- A step with a choice: the lifted recursion takes a supply. -/
@[logic] def addC : N → N → N
  | .zero, y => y
  | .succ x, y => N.succ (addC x y) <|> N.zero

/-- A recursive scrutinee over it. -/
@[logic] def allocHaz : N :=
  let x : N := free
  match addC x x with
  | .zero => N.zero
  | .succ p => p

/--
error: #logic_pairing: `Cleap.Bridge.V7Tests.addC.L` takes a supply (its step allocates): the table doesn't read a recursion that allocates (step V7 W8, Q25). The premise such a family would need, its support at every fuel (`hts` of `CmpF.caseRec`, `hzs`/`hfs` of `CmpF.recNat`), isn't generated for it
-/
#guard_msgs in
#logic_pairing allocHaz

/--
info: #logic_pairing? Cleap.Bridge.V7Tests.allocHaz: the shared translation is refused, which blocks both halves:
#logic_pairing: `Cleap.Bridge.V7Tests.addC.L` takes a supply (its step allocates): the table doesn't read a recursion that allocates (step V7 W8, Q25). The premise such a family would need, its support at every fuel (`hts` of `CmpF.caseRec`, `hzs`/`hfs` of `CmpF.recNat`), isn't generated for it
-/
#guard_msgs in
#logic_pairing? allocHaz

/-! ## M7: axioms -/

/--
info: 'Cleap.Bridge.CaseRecTests.caseHaz.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.CaseRecTests.caseHaz.correct

/--
info: 'Cleap.Bridge.V7Tests.shareHaz.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms shareHaz.correct

/--
info: 'Cleap.Bridge.V7Tests.shareHaz_diagonal' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms shareHaz_diagonal

/--
info: 'Cleap.Bridge.V7Tests.shareHaz_answers_two' does not depend on any axioms
-/
#guard_msgs in
#print axioms shareHaz_answers_two

/--
info: 'Cleap.Bridge.V7Tests.failHaz.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms failHaz.correct

/--
info: 'Cleap.Bridge.V7Tests.failHaz_obs_succ' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms failHaz_obs_succ

/--
info: 'Cleap.Bridge.V7Tests.nestArg.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms nestArg.correct

end Cleap.Bridge.V7Tests
