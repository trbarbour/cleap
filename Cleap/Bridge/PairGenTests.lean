import Cleap.Meta.PairGen
import Cleap.Bridge.S5Call5
import Cleap.Bridge.PairUnifyGen
import Cleap.Bridge.CheckedPaired
import Cleap.Bridge.CheckedOps
import Cleap.Bridge.PairGenPins

open Cleap.Tests (N)

namespace Cleap.Bridge.PairGenTests

/-! ## G1–G3 -/

/--
info: Cleap.Bridge.LetFuelCall.call5.cmpF: 30 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×5, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairLetF.CmpF.letF ×1, Cleap.Bridge.PairRec.CmpF.recNat ×2, Cleap.Bridge.PairComplete.Cmp.var ×6, Cleap.Bridge.PairRecGen.CmpF.succ ×2, Cleap.Bridge.PairComplete.Supp.succ ×3, KicsLean.N.L.Approx.succ ×4, Cleap.Bridge.PairRec.Supp.recL ×1, Cleap.Bridge.PairLetF.LetCmp.of_mono ×1, Cleap.Bridge.PairGenRules.recL_mono_all ×2
Cleap.Bridge.LetFuelCall.call5.snd: 13 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairRec.Snd.recNat ×2, Cleap.Bridge.PairSound.Snd.var ×6, Cleap.Bridge.PairSound.Snd.succ ×2
reference forms: [Cleap.Tests.Constraints.add.toRef_rec]
-/
#guard_msgs in
#logic_pairing Cleap.Bridge.LetFuelCall.call5
/--
info: Cleap.Bridge.S5Guard.call6.cmpF: 34 rule applications: Cleap.Bridge.S5Guard.CmpF.choice ×1, Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×6, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.S5Guard.CmpF.atom ×1, Cleap.Bridge.PairLetF.CmpF.letF ×1, Cleap.Bridge.PairRec.CmpF.recNat ×2, Cleap.Bridge.PairComplete.Cmp.var ×6, Cleap.Bridge.PairRecGen.CmpF.succ ×2, Cleap.Bridge.PairComplete.Supp.succ ×3, KicsLean.N.L.Approx.succ ×4, Cleap.Bridge.PairRec.Supp.recL ×1, Cleap.Bridge.PairLetF.LetCmp.of_mono ×1, Cleap.Bridge.PairGenRules.recL_mono_all ×2, Cleap.Bridge.PairComplete.Cmp.nzero ×1
Cleap.Bridge.S5Guard.call6.snd: 18 rule applications: Cleap.Bridge.PairSound.Snd.choice ×1, Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.atom ×1, Cleap.Bridge.PairSound.OpsRel.cons ×1, Cleap.Bridge.PairSound.OpsRel.nil ×1, Cleap.Bridge.PairRec.Snd.recNat ×2, Cleap.Bridge.PairSound.Snd.var ×6, Cleap.Bridge.PairSound.Snd.succ ×2, Cleap.Bridge.PairSound.Snd.nzero ×1
reference forms: [Cleap.Tests.Constraints.add.toRef_rec]
-/
#guard_msgs in
#logic_pairing Cleap.Bridge.S5Guard.call6
/--
info: Cleap.Bridge.S5Guard.call6U.cmpF: 34 rule applications: Cleap.Bridge.S5Guard.CmpF.choice ×1, Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×6, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.S5Guard.CmpF.atom ×1, Cleap.Bridge.PairLetF.CmpF.letF ×1, Cleap.Bridge.PairRec.CmpF.recNat ×2, Cleap.Bridge.PairComplete.Cmp.var ×6, Cleap.Bridge.PairRecGen.CmpF.succ ×2, Cleap.Bridge.PairComplete.Supp.succ ×3, KicsLean.N.L.Approx.succ ×4, Cleap.Bridge.PairRec.Supp.recL ×1, Cleap.Bridge.PairLetF.LetCmp.of_mono ×1, Cleap.Bridge.PairGenRules.recL_mono_all ×2, Cleap.Bridge.PairComplete.Cmp.nzero ×1
Cleap.Bridge.S5Guard.call6U.snd: 18 rule applications: Cleap.Bridge.PairSound.Snd.choice ×1, Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.atom ×1, Cleap.Bridge.PairSound.OpsRel.cons ×1, Cleap.Bridge.PairSound.OpsRel.nil ×1, Cleap.Bridge.PairRec.Snd.recNat ×2, Cleap.Bridge.PairSound.Snd.var ×6, Cleap.Bridge.PairSound.Snd.succ ×2, Cleap.Bridge.PairSound.Snd.nzero ×1
reference forms: [Cleap.Tests.Constraints.add.toRef_rec]
-/
#guard_msgs in
#logic_pairing Cleap.Bridge.S5Guard.call6U
/--
info: Cleap.Tests.S5Evidence.predQ.cmpF: 12 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×2, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×2, Cleap.Bridge.PairComplete.Cmp.case ×1, Cleap.Bridge.PairComplete.Cmp.var ×2, Cleap.Bridge.PairComplete.Cmp.nzero ×1, Cleap.Bridge.S5Guard.Cmp.letVar ×1, Cleap.Bridge.PairComplete.Cmp.atom ×1
Cleap.Tests.S5Evidence.predQ.snd: 11 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.case ×1, Cleap.Bridge.PairSound.Snd.var ×3, Cleap.Bridge.PairSound.Snd.nzero ×1, Cleap.Bridge.PairSound.Snd.atom ×1, Cleap.Bridge.PairSound.OpsRel.cons ×1, Cleap.Bridge.PairSound.OpsRel.nil ×1
reference forms: [Cleap.Tests.S5Evidence.predQ.M1.toRef_case]
-/
#guard_msgs in
#logic_pairing Cleap.Tests.S5Evidence.predQ

/-! ## C2–C5 -/

/--
error: #logic_pairing: a guard on strict equality `=:=` (a unification) at [1,
 1]: the generated pairing has no rule for unification (t6's route stays by hand)
-/
#guard_msgs in
#logic_pairing Cleap.Bridge.PairUnifyGen.t6
/--
error: #logic_pairing: a checked conditional at [1, 1]: the generated pairing has no rule for it
-/
#guard_msgs in
#logic_pairing Cleap.Bridge.CheckedPaired.twoMinusOne

@[logic] def boolQ : Bool := Logic.free
/--
error: #logic_pairing: the query's result is not a number (its source term has type
  Source.Tm [] Source.Ty.bit
): a Boolean result or a pair is outside V4's fragment
-/
#guard_msgs in
#logic_pairing boolQ

@[logic] def c4x : N := (N.zero <|> N.succ N.zero) <|> N.zero
/--
info: Cleap.Bridge.PairGenTests.c4x.cmpF: 9 rule applications: Cleap.Bridge.S5Guard.CmpF.choice ×2, Cleap.Bridge.PairCompleteF.Cmp.toF ×3, Cleap.Bridge.PairComplete.Cmp.nzero ×3, Cleap.Bridge.PairRecGen.CmpF.succ ×1
Cleap.Bridge.PairGenTests.c4x.snd: 6 rule applications: Cleap.Bridge.PairSound.Snd.choice ×2, Cleap.Bridge.PairSound.Snd.nzero ×3, Cleap.Bridge.PairSound.Snd.succ ×1
reference forms: []
-/
#guard_msgs in
#logic_pairing c4x

namespace C4H
def L (_lvl : Nat) (s : KicsLean.Supply) : N.L :=
  Cleap.choice2 (Cleap.Supply.idAt 1 s)
    (fun _ => Cleap.choice2 (Cleap.Supply.idAt 1 s) (fun _ => N.L.zero) fun _ => N.L.succ N.L.zero)
    fun _ => N.L.zero
def ctxR : List Nat → Option KicsLean.Site := c4x.ctxR
def ctx : KicsLean.TypingCtx := c4x.ctx
end C4H
/--
error: #logic_pairing: two allocations share one site (root
  Supply.site 1 KicsLean.Supply.root): the allocation at [0]:
  Source.Tm.nzero.choice Source.Tm.nzero.succ
and the allocation at []:
  (Source.Tm.nzero.choice Source.Tm.nzero.succ).choice Source.Tm.nzero
(the disjointness goal
  ¬Supply.site 1 KicsLean.Supply.root ∈ [Supply.site 1 KicsLean.Supply.root]
fails)
-/
#guard_msgs in
#logic_pairing C4H from c4x

@[logic] def ign (_a : N) : N := N.zero
@[logic] def c5i : N := ign (let x : N := free; let y : N := free; (x =:= N.succ y) &> y)
/--
info: Cleap.Bridge.PairGenTests.c5i.cmpF: 4 rule applications: Cleap.Bridge.PairLetF.CmpF.letDrop ×1, Cleap.Bridge.PairLetF.Demandless.nzero ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×1, Cleap.Bridge.PairComplete.Cmp.nzero ×1
Cleap.Bridge.PairGenTests.c5i.snd: 2 rule applications: Cleap.Bridge.PairLetF.Snd.letDrop ×1, Cleap.Bridge.PairSound.Snd.nzero ×1
reference forms: []
-/
#guard_msgs in
#logic_pairing c5i

/-! ## G7 -/

/--
error: #logic_pairing: the generated program does not match its source term: predicted
  KicsLean.N.L.hole (KicsLean.ID.prog ?m.1)
but the program has
  (KicsLean.NonDet.hole (Supply.idAt 1 KicsLean.Supply.root)).toRef
the prediction of the source subterm at [0, 0, 1]:
  Source.Tm.var Source.Var.here
-/
#guard_msgs in
#logic_pairing Cleap.Bridge.S5Call5.call5M from Cleap.Bridge.LetFuelCall.call5
/--
error: #logic_pairing: the generated program does not match its source term: predicted
  KicsLean.ID.prog ?m.1
but the program has
  Supply.idAt 1 KicsLean.Supply.root
the prediction of the source subterm at [0, 0]:
  Source.Tm.nzero.succ.choice Source.Tm.nzero.succ.succ
-/
#guard_msgs in
#logic_pairing Cleap.Bridge.LetFuelCall.call4M from Cleap.Bridge.LetFuelCall.call4
/--
info: Cleap.Bridge.S5Call5.call5M.cmpF: 57 rule applications: Cleap.Bridge.PairLetF.CmpF.letF ×2, Cleap.Bridge.PairGenRules.CmpF.letC ×2, Cleap.Bridge.PairCompleteF.Cmp.toF ×8, Cleap.Bridge.PairComplete.Cmp.free ×2, Cleap.Bridge.PairComplete.Supp.hole ×6, Cleap.Bridge.PairRec.CmpF.recNat ×3, Cleap.Bridge.PairComplete.Cmp.var ×9, Cleap.Bridge.PairRecGen.CmpF.succ ×3, Cleap.Bridge.PairComplete.Supp.succ ×5, KicsLean.N.L.Approx.succ ×8, Cleap.Bridge.PairRec.Supp.recL ×2, Cleap.Bridge.PairLetF.LetCmp.of_mono ×2, Cleap.Bridge.PairGenRules.recL_mono_all ×5
Cleap.Bridge.S5Call5.call5M.snd: 21 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×4, Cleap.Bridge.PairSound.Snd.free ×2, Cleap.Bridge.PairRec.Snd.recNat ×3, Cleap.Bridge.PairSound.Snd.var ×9, Cleap.Bridge.PairSound.Snd.succ ×3
reference forms: [Cleap.Tests.Constraints.add.toRef_rec]
-/
#guard_msgs in
#logic_pairing Cleap.Bridge.S5Call5.call5M

/-! ## H8: the generated and hand proofs prove the same statements -/

example : type_of% @Cleap.Bridge.LetFuelCall.call5_cmpF := Cleap.Bridge.LetFuelCall.call5.cmpF
example : type_of% @Cleap.Bridge.S5Guard.call6_cmpF := Cleap.Bridge.S5Guard.call6.cmpF
example : type_of% @Cleap.Bridge.S5Guard.call6U_cmpF := Cleap.Bridge.S5Guard.call6U.cmpF
example : type_of% @Cleap.Bridge.LetFuelCall.call5_snd :=
  fun n σ hσ => Cleap.Bridge.LetFuelCall.call5.snd n σ hσ
example : type_of% @Cleap.Bridge.S5Guard.predQ_natOnly := Cleap.Tests.S5Evidence.predQ.natOnly

/-! ## G4: coverage from generated evidence only -/

/-- **G4, `call5`.** One application of `covered_of_cmpF`, every argument generated. -/
theorem call5_covered_gen : type_of% @Cleap.Bridge.S5Call5.call5_covered :=
  Cleap.Bridge.S5Guard.covered_of_cmpF Cleap.Bridge.LetFuelCall.call5.R Cleap.Bridge.LetFuelCall.call5.cmpF
    Cleap.Bridge.LetFuelCall.call5.natOnly Cleap.Bridge.LetFuelCall.call5.good
    Cleap.Bridge.LetFuelCall.call5.typed Cleap.Bridge.LetFuelCall.call5.keyCons
    Cleap.Bridge.LetFuelCall.call5.legal Cleap.Bridge.LetFuelCall.call5.bbranching

/-- **G4, `call6`.** -/
theorem call6_covered_gen : type_of% @Cleap.Bridge.S5Guard.call6_covered :=
  Cleap.Bridge.S5Guard.covered_of_cmpF Cleap.Bridge.S5Guard.call6.R Cleap.Bridge.S5Guard.call6.cmpF
    Cleap.Bridge.S5Guard.call6.natOnly Cleap.Bridge.S5Guard.call6.good
    Cleap.Bridge.S5Guard.call6.typed Cleap.Bridge.S5Guard.call6.keyCons
    Cleap.Bridge.S5Guard.call6.legal Cleap.Bridge.S5Guard.call6.bbranching

/-- **G4, `call6U`.** -/
theorem call6U_covered_gen : type_of% @Cleap.Bridge.S5Guard.call6U_covered :=
  Cleap.Bridge.S5Guard.covered_of_cmpF Cleap.Bridge.S5Guard.call6U.R Cleap.Bridge.S5Guard.call6U.cmpF
    Cleap.Bridge.S5Guard.call6U.natOnly Cleap.Bridge.S5Guard.call6U.good
    Cleap.Bridge.S5Guard.call6U.typed Cleap.Bridge.S5Guard.call6U.keyCons
    Cleap.Bridge.S5Guard.call6U.legal Cleap.Bridge.S5Guard.call6U.bbranching

/-- **G4, `predQ`.** -/
theorem predQ_covered_gen : type_of% @Cleap.Bridge.S5Guard.predQ_covered :=
  Cleap.Bridge.S5Guard.covered_of_cmpF Cleap.Tests.S5Evidence.predQ.R Cleap.Tests.S5Evidence.predQ.cmpF
    Cleap.Tests.S5Evidence.predQ.natOnly Cleap.Tests.S5Evidence.predQ.good
    Cleap.Tests.S5Evidence.predQ.typed Cleap.Tests.S5Evidence.predQ.keyCons
    Cleap.Tests.S5Evidence.predQ.legal Cleap.Tests.S5Evidence.predQ.bbranching

/-! ## G5: source soundness of `call5`'s run -/

open KicsLean (Valuation Coherent Instance roundI) in
open Cleap.Source (Total Val) in
/-- **G5.** Every candidate of every round, at every fee slice and schedule, that holds under a
coherent valuation `σ` with an instance `w`, has `w = (m + m) + (m + m)`: the generated soundness
`call5.snd` and the soundness of the search, with no table. -/
theorem call5_run_sound (slice : Nat) (sch : KicsLean.ISchedule) (j : Nat) {σ : Valuation}
    (hσ : Coherent σ) {c : KicsLean.Candidate N.L}
    (hc : c ∈ (roundI Cleap.Bridge.LetFuelCall.call5.ctx slice sch
      Cleap.Bridge.LetFuelCall.call5.R.run j).candidates)
    (hH : c.answer.branch.Holds Cleap.Bridge.LetFuelCall.call5.ctx σ) {w : N}
    (hI : Instance σ c.answer.value w) : ∃ m, w = N.L.ofVal ((m + m) + (m + m)) := by
  have hs := KicsLean.searchP_sound (β := N) _ (Cleap.Bridge.LetFuelCall.call5.good _)
    (Cleap.Bridge.LetFuelCall.call5.typed _) hc hH hI
  change (KicsLean.BranchTerm.semA σ
    (Cleap.Bridge.LetFuelCall.call5.L _ KicsLean.Supply.root).toRef).map _ = _ at hs
  obtain ⟨w', hw, he⟩ := KicsLean.Transport.Sem.map_eq_value hs
  have hp := (Cleap.Bridge.PVal.pval_iff σ _ w').mp hw
  have hd := Cleap.Bridge.LetFuelCall.call5.snd (sch.stage j).fuel σ hσ
  unfold Cleap.Bridge.PairSound.Snd at hd
  rw [hp] at hd
  obtain ⟨m, e⟩ := (Cleap.Bridge.LetFuelCall.call5_obs _).mp ⟨Total.ofNat w', hd⟩
  obtain rfl := Val.ofNat_injective e
  exact ⟨m, by rw [← he]; rfl⟩

/-! ## G6: `call6U_only_zero` from the generated soundness -/

open Cleap.Source (Derives Val Env) in
/-- `call6U`'s term derives no number but `0`: its guard `b + 1 ≤ 0` holds of no number. -/
theorem call6U_derives {w : Nat} (h : Derives Env.nil (source% Cleap.Bridge.S5Guard.call6U)
    (Val.ofNat w)) : w = 0 := by
  rcases Derives.choice_iff.mp h with h | h
  · obtain ⟨u, -, h⟩ := Derives.let_iff.mp h
    rcases Derives.guard_iff.mp h with e | ⟨hc, -⟩
    · exact absurd e Cleap.Bridge.LetFuelCall.ofNat_ne_bot
    rcases Derives.atom_iff.mp hc with hb | ⟨-, s, hs, ht⟩
    · exact nomatch hb
    simp only [Cleap.Source.linVal] at hs
    split at hs
    next _ _ _ _ _ h0 =>
      injection hs with hs
      subst hs
      cases h0
      simp only [Cleap.Source.Rel.test, decide_eq_true_eq, Int.ofNat_eq_coe] at ht
      omega
    · cases hs
  · exact Val.ofNat_injective ((Cleap.Source.Total.ofNat w).le_eq (Derives.nzero_iff.mp h))

open KicsLean (Valuation Coherent Instance roundI) in
/-- **G6.** `call6U_only_zero`, from `call6U.snd` and the soundness of the search: at every index
of every schedule and every fee slice, a candidate that holds under a coherent `σ` has only `0`
as an instance. -/
theorem call6U_only_zero_gen (slice : Nat) (sch : KicsLean.ISchedule) (j : Nat) {σ : Valuation}
    (hσ : Coherent σ) {c : KicsLean.Candidate N.L}
    (hc : c ∈ (roundI Cleap.Bridge.S5Guard.call6U.ctx slice sch
      Cleap.Bridge.S5Guard.call6U.R.run j).candidates)
    (hH : c.answer.branch.Holds Cleap.Bridge.S5Guard.call6U.ctx σ) {w : N}
    (hI : Instance σ c.answer.value w) : w = N.L.ofVal 0 := by
  have hs := KicsLean.searchP_sound (β := N) _ (Cleap.Bridge.S5Guard.call6U.good _)
    (Cleap.Bridge.S5Guard.call6U.typed _) hc hH hI
  change (KicsLean.BranchTerm.semA σ
    (Cleap.Bridge.S5Guard.call6U.L _ KicsLean.Supply.root).toRef).map _ = _ at hs
  obtain ⟨w', hw, he⟩ := KicsLean.Transport.Sem.map_eq_value hs
  have hp := (Cleap.Bridge.PVal.pval_iff σ _ w').mp hw
  have hd := Cleap.Bridge.S5Guard.call6U.snd (sch.stage j).fuel σ hσ
  unfold Cleap.Bridge.PairSound.Snd at hd
  rw [hp] at hd
  obtain rfl := call6U_derives hd
  rw [← he]; rfl

/-! ## G7: the mutant's own pairing observes 2 -/

/-- **G7.** `call5M` (a fresh unknown inside each copy) is refused against `call5`'s source term
(pinned above), and its pairing with its own source term makes `2` an observation of that term,
which `call5`'s term never observes (`call5_obs`). -/
theorem call5M_obs_two : Cleap.Source.Obs (source% Cleap.Bridge.S5Call5.call5M)
    (Cleap.Source.Val.ofNat 2) :=
  Cleap.Bridge.PairSound.answersA_sound (P := fun n s => (Cleap.Bridge.S5Call5.call5M.L n s).toRef)
    (fun n σ hσ => Cleap.Bridge.S5Call5.call5M.snd n σ hσ) _ Cleap.Bridge.S5Call5.call5M_answers_two

/-! ## C1 after V4.3: the route theorems apply no pairing rule -/

/--
info: PairGenTests.call5_covered_gen: 0 rule applications: ; hand lemmas called: LetFuelCall.call5.bbranching, LetFuelCall.call5.cmpF, LetFuelCall.call5.good, LetFuelCall.call5.keyCons, LetFuelCall.call5.legal, LetFuelCall.call5.natOnly, LetFuelCall.call5.typed, S5Guard.covered_of_cmpF
---
info: PairGenTests.call6_covered_gen: 0 rule applications: ; hand lemmas called: S5Guard.call6.bbranching, S5Guard.call6.cmpF, S5Guard.call6.good, S5Guard.call6.keyCons, S5Guard.call6.legal, S5Guard.call6.natOnly, S5Guard.call6.typed, S5Guard.covered_of_cmpF
---
info: PairGenTests.call6U_covered_gen: 0 rule applications: ; hand lemmas called: S5Guard.call6U.bbranching, S5Guard.call6U.cmpF, S5Guard.call6U.good, S5Guard.call6U.keyCons, S5Guard.call6U.legal, S5Guard.call6U.natOnly, S5Guard.call6U.typed, S5Guard.covered_of_cmpF
---
info: PairGenTests.predQ_covered_gen: 0 rule applications: ; hand lemmas called: S5Guard.covered_of_cmpF
-/
#guard_msgs in
run_meta Cleap.Bridge.PairGenPins.report [`Cleap.Bridge.PairGenTests.call5_covered_gen,
  `Cleap.Bridge.PairGenTests.call6_covered_gen, `Cleap.Bridge.PairGenTests.call6U_covered_gen,
  `Cleap.Bridge.PairGenTests.predQ_covered_gen]

/-! ## C7: axioms of the generated proofs -/

/--
info: 'Cleap.Bridge.LetFuelCall.call5.cmpF' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.LetFuelCall.call5.cmpF
/--
info: 'Cleap.Bridge.LetFuelCall.call5.snd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.LetFuelCall.call5.snd
/--
info: 'Cleap.Bridge.S5Guard.call6.cmpF' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.S5Guard.call6.cmpF
/--
info: 'Cleap.Bridge.S5Guard.call6.snd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.S5Guard.call6.snd
/--
info: 'Cleap.Bridge.S5Guard.call6U.cmpF' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.S5Guard.call6U.cmpF
/--
info: 'Cleap.Bridge.S5Guard.call6U.snd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.S5Guard.call6U.snd
/--
info: 'Cleap.Tests.S5Evidence.predQ.cmpF' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Tests.S5Evidence.predQ.cmpF
/--
info: 'Cleap.Tests.S5Evidence.predQ.snd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Tests.S5Evidence.predQ.snd
/--
info: 'Cleap.Tests.Constraints.add.toRef_rec' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Tests.Constraints.add.toRef_rec
/--
info: 'Cleap.Tests.S5Evidence.predQ.M1.toRef_case' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Tests.S5Evidence.predQ.M1.toRef_case
/--
info: 'Cleap.Bridge.LetFuelCall.call5.natOnly' does not depend on any axioms
-/
#guard_msgs in
#print axioms Cleap.Bridge.LetFuelCall.call5.natOnly
/--
info: 'Cleap.Bridge.PairGenTests.call5_covered_gen' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms call5_covered_gen
/--
info: 'Cleap.Bridge.PairGenTests.call6_covered_gen' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms call6_covered_gen
/--
info: 'Cleap.Bridge.PairGenTests.call6U_covered_gen' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms call6U_covered_gen
/--
info: 'Cleap.Bridge.PairGenTests.predQ_covered_gen' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms predQ_covered_gen
/--
info: 'Cleap.Bridge.PairGenTests.call5_run_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms call5_run_sound
/--
info: 'Cleap.Bridge.PairGenTests.call6U_only_zero_gen' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms call6U_only_zero_gen
/--
info: 'Cleap.Bridge.PairGenTests.call5M_obs_two' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms call5M_obs_two

end Cleap.Bridge.PairGenTests
