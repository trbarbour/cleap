import Cleap.Meta.PairGen
import Cleap.Bridge.S5Call5
import Cleap.Bridge.PairUnifyGen
import Cleap.Bridge.CheckedPaired
import Cleap.Bridge.CheckedOps
import Cleap.Bridge.PairGenPins
import Cleap.Bridge.PairGenReg

open Cleap.Std (N)

namespace Cleap.Bridge.PairGenTests

/-! ## C2–C5 -/

/--
error: #logic_pairing: a guard on strict equality `=:=` (a unification) at [1, 1]: the generated pairing has no rule for unification (t6's route stays by hand)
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
info: Cleap.Bridge.PairGenTests.c4x.cmpF: 9 rule applications: Cleap.Bridge.PairRoute.CmpF.choice ×2, Cleap.Bridge.PairCompleteF.Cmp.toF ×3, Cleap.Bridge.PairComplete.Cmp.nzero ×3, Cleap.Bridge.PairRecGen.CmpF.succ ×1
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
  KicsLean.N.L.hole (KicsLean.ID.prog (Supply.site 1 KicsLean.Supply.root))
but the program has
  (KicsLean.NonDet.hole (Supply.idAt 0 KicsLean.Supply.root)).toRef
the prediction of the source subterm at [0]:
  Source.Tm.free
read through the variable at [1, 0, 1]
Supply.site 1
  KicsLean.Supply.root is the root allocated at [0] (one unknown or choice of the source, shared by every use of its variable)
-/
#guard_msgs in
#logic_pairing Cleap.Bridge.S5Call5.call5M from Cleap.Bridge.LetFuelCall.call5
/--
error: #logic_pairing: the generated program does not match its source term: predicted
  KicsLean.ID.prog (Supply.site 1 KicsLean.Supply.root)
but the program has
  Supply.idAt 0 KicsLean.Supply.root
the prediction of the source subterm (approximate: the smallest enclosing subterm) at [0, 0]:
  Source.Tm.nzero.succ.choice Source.Tm.nzero.succ.succ
read through the variable at [0, 1, 1, 0]
Supply.site 1
  KicsLean.Supply.root is the root allocated at [0, 0] (one unknown or choice of the source, shared by every use of its variable)
-/
#guard_msgs in
#logic_pairing Cleap.Bridge.LetFuelCall.call4M from Cleap.Bridge.LetFuelCall.call4
/--
info: Cleap.Bridge.S5Call5.call5M.cmpF: 57 rule applications: Cleap.Bridge.PairLetF.CmpF.letF ×2, Cleap.Bridge.PairGenRules.CmpF.letC ×2, Cleap.Bridge.PairCompleteF.Cmp.toF ×8, Cleap.Bridge.PairComplete.Cmp.free ×2, Cleap.Bridge.PairComplete.Supp.hole ×6, Cleap.Bridge.PairRec.CmpF.recNat ×3, Cleap.Bridge.PairComplete.Cmp.var ×9, Cleap.Bridge.PairRecGen.CmpF.succ ×3, Cleap.Bridge.PairComplete.Supp.succ ×5, KicsLean.N.L.Approx.succ ×8, Cleap.Bridge.PairRec.Supp.recL ×2, Cleap.Bridge.PairLetF.LetCmp.of_mono ×2, Cleap.Bridge.PairGenRules.recL_mono_all ×5
Cleap.Bridge.S5Call5.call5M.snd: 21 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×4, Cleap.Bridge.PairSound.Snd.free ×2, Cleap.Bridge.PairRec.Snd.recNat ×3, Cleap.Bridge.PairSound.Snd.var ×9, Cleap.Bridge.PairSound.Snd.succ ×3
reference forms: [Cleap.Std.add.toRef_rec]
-/
#guard_msgs in
#logic_pairing Cleap.Bridge.S5Call5.call5M

/-! ## The census: the hand-paired number queries of `LetFuelCall` and `CallReading`, and the
refusals at the table's edges -/

/--
info: Cleap.Bridge.LetFuelCall.call3.cmpF: 56 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×2, Cleap.Bridge.PairRoute.CmpF.choice ×2, Cleap.Bridge.PairCompleteF.Cmp.toF ×8, Cleap.Bridge.PairComplete.Cmp.nzero ×4, Cleap.Bridge.PairRecGen.CmpF.succ ×8, Cleap.Bridge.PairGenRules.Supp.choice2 ×2, Cleap.Bridge.PairComplete.Supp.zero ×4, Cleap.Bridge.PairComplete.Supp.succ ×9, Cleap.Bridge.PairLetF.CmpF.letF ×1, Cleap.Bridge.PairRec.CmpF.recNat ×2, Cleap.Bridge.PairComplete.Cmp.var ×6, KicsLean.N.L.Approx.succ ×4, Cleap.Bridge.PairRec.Supp.recL ×1, Cleap.Bridge.PairLetF.LetCmp.of_mono ×1, Cleap.Bridge.PairGenRules.recL_mono_all ×2
Cleap.Bridge.LetFuelCall.call3.snd: 25 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×3, Cleap.Bridge.PairSound.Snd.choice ×2, Cleap.Bridge.PairSound.Snd.nzero ×4, Cleap.Bridge.PairSound.Snd.succ ×8, Cleap.Bridge.PairRec.Snd.recNat ×2, Cleap.Bridge.PairSound.Snd.var ×6
reference forms: [Cleap.Std.add.toRef_rec]
-/
#guard_msgs in
#logic_pairing Cleap.Bridge.LetFuelCall.call3
/--
info: Cleap.Bridge.LetFuelCall.call4.cmpF: 55 rule applications: Cleap.Bridge.PairLetF.CmpF.letF ×1, Cleap.Bridge.PairGenRules.CmpF.letC ×2, Cleap.Bridge.PairRoute.CmpF.choice ×1, Cleap.Bridge.PairRecGen.CmpF.succ ×6, Cleap.Bridge.PairCompleteF.Cmp.toF ×7, Cleap.Bridge.PairComplete.Cmp.nzero ×3, Cleap.Bridge.PairGenRules.Supp.choice2 ×2, Cleap.Bridge.PairComplete.Supp.succ ×11, Cleap.Bridge.PairComplete.Supp.zero ×6, Cleap.Bridge.PairRec.CmpF.recNat ×2, Cleap.Bridge.PairComplete.Cmp.var ×6, KicsLean.N.L.Approx.succ ×4, Cleap.Bridge.PairRec.Supp.recL ×1, Cleap.Bridge.PairLetF.LetCmp.of_mono ×1, Cleap.Bridge.PairGenRules.recL_mono_all ×2
Cleap.Bridge.LetFuelCall.call4.snd: 21 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×3, Cleap.Bridge.PairSound.Snd.choice ×1, Cleap.Bridge.PairSound.Snd.succ ×6, Cleap.Bridge.PairSound.Snd.nzero ×3, Cleap.Bridge.PairRec.Snd.recNat ×2, Cleap.Bridge.PairSound.Snd.var ×6
reference forms: [Cleap.Std.add.toRef_rec]
-/
#guard_msgs in
#logic_pairing Cleap.Bridge.LetFuelCall.call4
/--
info: Cleap.Bridge.LetFuelCall.loopArg.cmpF: 4 rule applications: Cleap.Bridge.PairLetF.CmpF.letDrop ×1, Cleap.Bridge.PairLetF.Demandless.nzero ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×1, Cleap.Bridge.PairComplete.Cmp.nzero ×1
Cleap.Bridge.LetFuelCall.loopArg.snd: 2 rule applications: Cleap.Bridge.PairLetF.Snd.letDrop ×1, Cleap.Bridge.PairSound.Snd.nzero ×1
reference forms: [Cleap.Std.add.toRef_rec]
-/
#guard_msgs in
#logic_pairing Cleap.Bridge.LetFuelCall.loopArg
/--
info: Cleap.Bridge.LetFuelCall.atomArg.cmpF: 4 rule applications: Cleap.Bridge.PairLetF.CmpF.letDrop ×1, Cleap.Bridge.PairLetF.Demandless.nzero ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×1, Cleap.Bridge.PairComplete.Cmp.nzero ×1
Cleap.Bridge.LetFuelCall.atomArg.snd: 2 rule applications: Cleap.Bridge.PairLetF.Snd.letDrop ×1, Cleap.Bridge.PairSound.Snd.nzero ×1
reference forms: []
-/
#guard_msgs in
#logic_pairing Cleap.Bridge.LetFuelCall.atomArg
/--
info: Cleap.Bridge.LetFuelCall.atomDbl.cmpF: 28 rule applications: Cleap.Bridge.PairLetF.CmpF.letF ×1, Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×4, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×3, Cleap.Bridge.PairRoute.CmpF.atom ×1, Cleap.Bridge.PairComplete.Cmp.var ×4, Cleap.Bridge.PairGenRules.Supp.ensureL_linAtom ×1, Cleap.Bridge.PairGenRules.OpsSupp.cons ×1, Cleap.Bridge.PairGenRules.OpsSupp.nil ×1, Cleap.Bridge.PairRec.CmpF.recNat ×1, Cleap.Bridge.PairRecGen.CmpF.succ ×1, Cleap.Bridge.PairComplete.Supp.succ ×1, KicsLean.N.L.Approx.succ ×2, Cleap.Bridge.PairLetF.LetCmp.of_mono ×1, Cleap.Bridge.PairGenRules.ensureL_linAtom_mono ×1, KicsLean.OpsLe.cons ×1, KicsLean.OpsLe.nil ×1, Cleap.Bridge.PairGenRules.recL_mono_all ×1
Cleap.Bridge.LetFuelCall.atomDbl.snd: 12 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.atom ×1, Cleap.Bridge.PairSound.OpsRel.cons ×1, Cleap.Bridge.PairSound.OpsRel.nil ×1, Cleap.Bridge.PairSound.Snd.var ×4, Cleap.Bridge.PairRec.Snd.recNat ×1, Cleap.Bridge.PairSound.Snd.succ ×1
reference forms: [Cleap.Std.add.toRef_rec]
-/
#guard_msgs in
#logic_pairing Cleap.Bridge.LetFuelCall.atomDbl
/--
info: Cleap.Bridge.CallReading.call1.cmpF: 24 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairRoute.CmpF.choice ×1, Cleap.Bridge.PairRecGen.CmpF.succ ×4, Cleap.Bridge.PairCompleteF.Cmp.toF ×4, Cleap.Bridge.PairComplete.Cmp.nzero ×2, Cleap.Bridge.PairGenRules.Supp.choice2 ×1, Cleap.Bridge.PairComplete.Supp.succ ×4, Cleap.Bridge.PairComplete.Supp.zero ×2, Cleap.Bridge.PairRec.CmpF.recNat ×1, Cleap.Bridge.PairComplete.Cmp.var ×3, KicsLean.N.L.Approx.succ ×1
Cleap.Bridge.CallReading.call1.snd: 12 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.choice ×1, Cleap.Bridge.PairSound.Snd.succ ×4, Cleap.Bridge.PairSound.Snd.nzero ×2, Cleap.Bridge.PairRec.Snd.recNat ×1, Cleap.Bridge.PairSound.Snd.var ×3
reference forms: [Cleap.Std.add.toRef_rec]
-/
#guard_msgs in
#logic_pairing Cleap.Bridge.CallReading.call1
/--
info: Cleap.Bridge.CallReading.call2.cmpF: 42 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×2, Cleap.Bridge.PairRoute.CmpF.choice ×2, Cleap.Bridge.PairCompleteF.Cmp.toF ×6, Cleap.Bridge.PairComplete.Cmp.nzero ×4, Cleap.Bridge.PairRecGen.CmpF.succ ×8, Cleap.Bridge.PairGenRules.Supp.choice2 ×2, Cleap.Bridge.PairComplete.Supp.zero ×4, Cleap.Bridge.PairComplete.Supp.succ ×8, Cleap.Bridge.PairRec.CmpF.recNat ×1, Cleap.Bridge.PairComplete.Cmp.var ×3, KicsLean.N.L.Approx.succ ×2
Cleap.Bridge.CallReading.call2.snd: 20 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.choice ×2, Cleap.Bridge.PairSound.Snd.nzero ×4, Cleap.Bridge.PairSound.Snd.succ ×8, Cleap.Bridge.PairRec.Snd.recNat ×1, Cleap.Bridge.PairSound.Snd.var ×3
reference forms: [Cleap.Bridge.CallReading.aff.toRef_rec]
-/
#guard_msgs in
#logic_pairing Cleap.Bridge.CallReading.call2
/--
info: Cleap.Bridge.CallReading.callKonst.cmpF: 4 rule applications: Cleap.Bridge.PairLetF.CmpF.letDrop ×1, Cleap.Bridge.PairLetF.Demandless.nzero ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×1, Cleap.Bridge.PairComplete.Cmp.nzero ×1
Cleap.Bridge.CallReading.callKonst.snd: 2 rule applications: Cleap.Bridge.PairLetF.Snd.letDrop ×1, Cleap.Bridge.PairSound.Snd.nzero ×1
reference forms: []
-/
#guard_msgs in
#logic_pairing Cleap.Bridge.CallReading.callKonst
/--
error: source%: the call of `Cleap.Bridge.PairRecGen.mixGM` is not in the fragment: the reader can't read `Cleap.Bridge.PairRecGen.mixGM` open: source%: only a `match` on one scrutinee is in the fragment
  match x✝¹, x✝ with
  | N.zero, x => N.zero
  | p.succ, N.zero => p.succ
  | p.succ, q.succ => (LogicSkel.Cleap.Std.add p (LogicSkel.Cleap.Bridge.V2Regressions.mixG q)).succ
-/
#guard_msgs in
#logic_pairing Cleap.Bridge.PairRecGen.mixQM

/-- A case whose successor branch recurs: generated since step V6.4, by `CaseRec.CmpF.caseF`
(M1 pinned the refusal before it). -/
@[logic] def caseRec : N :=
  let x : N := free
  match x with
  | .zero => N.zero
  | .succ p => Cleap.Std.add p p
/--
info: Cleap.Bridge.PairGenTests.caseRec.cmpF: 19 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×4, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.CaseRec.CmpF.caseF ×1, Cleap.Bridge.PairComplete.Cmp.var ×4, Cleap.Bridge.PairComplete.Cmp.nzero ×1, Cleap.Bridge.PairRec.CmpF.recNat ×1, Cleap.Bridge.PairRecGen.CmpF.succ ×1, Cleap.Bridge.PairComplete.Supp.succ ×1, KicsLean.N.L.Approx.succ ×2, Cleap.Bridge.PairGenRules.recL_mono_all ×1
Cleap.Bridge.PairGenTests.caseRec.snd: 10 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.case ×1, Cleap.Bridge.PairSound.Snd.var ×4, Cleap.Bridge.PairSound.Snd.nzero ×1, Cleap.Bridge.PairRec.Snd.recNat ×1, Cleap.Bridge.PairSound.Snd.succ ×1
reference forms: [Cleap.Bridge.PairGenTests.caseRec.M1.toRef_case, Cleap.Std.add.toRef_rec]
-/
#guard_msgs in
#logic_pairing caseRec

/-- A guard on a unification inside a fuel-dependent bound term. -/
@[logic] def eqDbl : N :=
  Cleap.Bridge.LetFuelCall.dbl (let x : N := free; let y : N := free; (x =:= N.succ y) &> y)
/--
error: #logic_pairing: a guard on strict equality `=:=` (a unification) at [1, 1, 0]: the generated pairing has no rule for unification (t6's route stays by hand)
-/
#guard_msgs in
#logic_pairing eqDbl

/-- A recursion whose recursive call changes its parameter. -/
@[logic] def shift : N → N → N
  | .zero, y => y
  | .succ x, y => shift x (N.succ y)
@[logic] def shiftQ : N := let a : N := free; shift a a
/--
error: source%: the recursive call must be on the predecessor, with the other parameters unchanged
  LogicSkel.Cleap.Bridge.PairGenTests.shift p a.succ
-/
#guard_msgs in
#logic_pairing shiftQ

/-- A recursion with two fixed parameters. -/
@[logic] def add3 : N → N → N → N
  | .zero, y, z => Cleap.Std.add y z
  | .succ x, y, z => N.succ (add3 x y z)
@[logic] def add3Q : N := let a : N := free; add3 a a a
/--
error: #logic_pairing: `Cleap.Bridge.PairGenTests.add3.L` is not a generated recursion with at most one fixed parameter (two or more are outside the table, step V7 W8), nor a match on one number whose alternatives are `0` and `succ p`, or `0`, `succ 0` and `succ (succ w)`, with numbers as results
-/
#guard_msgs in
#logic_pairing add3Q

/-- After the refused `C4H`, nothing of it was emitted (H5). -/
example : (`Cleap.Bridge.PairGenTests.C4H.T).isAnonymous = false := rfl
run_meta do
  if (← Lean.getEnv).contains `Cleap.Bridge.PairGenTests.C4H.T then
    throwError "C4H.T was emitted by a refused run"

/-! ## H8: the generated and hand proofs prove the same statements -/

example : type_of% @Cleap.Bridge.LetFuelCall.call5_cmpF := Cleap.Bridge.LetFuelCall.call5.cmpF
example : type_of% @Cleap.Bridge.S5Guard.call6_cmpF := Cleap.Bridge.S5Guard.call6.cmpF
example : type_of% @Cleap.Bridge.S5Guard.call6U_cmpF := Cleap.Bridge.S5Guard.call6U.cmpF
example : type_of% @Cleap.Bridge.LetFuelCall.call5_snd :=
  fun n σ hσ => Cleap.Bridge.LetFuelCall.call5.snd n σ hσ
example : type_of% @Cleap.Bridge.S5Guard.predQ_natOnly := Cleap.Tests.S5Evidence.predQ.natOnly

/-! ## G7: the mutant's own pairing observes 2 -/

/-- **G7.** `call5M` (a fresh unknown inside each copy) is refused against `call5`'s source term
(pinned above), and its pairing with its own source term makes `2` an observation of that term,
which `call5`'s term never observes (`call5_obs`). -/
theorem call5M_obs_two : Cleap.Source.Obs (source% Cleap.Bridge.S5Call5.call5M)
    (Cleap.Source.Val.ofNat 2) :=
  Cleap.Bridge.PairSound.answersA_sound (P := fun n s => (Cleap.Bridge.S5Call5.call5M.L n s).toRef)
    (fun n σ hσ => Cleap.Bridge.S5Call5.call5M.snd n σ hσ) _ Cleap.Bridge.S5Call5.call5M_answers_two

/-! ## C1 after V5.4: the generated claims apply no pairing rule -/

/--
info: LetFuelCall.call5.covered: 0 rule applications: ; hand lemmas called: LetFuelCall.call5.bbranching, LetFuelCall.call5.cmpF, LetFuelCall.call5.good, LetFuelCall.call5.keyCons, LetFuelCall.call5.legal, LetFuelCall.call5.natOnly, LetFuelCall.call5.typed, PairRoute.covered_of_pairing_at, defaultSchedule_leaf, defaultSchedule_resource
---
info: S5Guard.call6.covered: 0 rule applications: ; hand lemmas called: PairRoute.covered_of_pairing_at, S5Guard.call6.bbranching, S5Guard.call6.cmpF, S5Guard.call6.good, S5Guard.call6.keyCons, S5Guard.call6.legal, S5Guard.call6.natOnly, S5Guard.call6.typed, defaultSchedule_leaf, defaultSchedule_resource
---
info: S5Guard.call6U.covered: 0 rule applications: ; hand lemmas called: PairRoute.covered_of_pairing_at, S5Guard.call6U.bbranching, S5Guard.call6U.cmpF, S5Guard.call6U.good, S5Guard.call6U.keyCons, S5Guard.call6U.legal, S5Guard.call6U.natOnly, S5Guard.call6U.typed, defaultSchedule_leaf, defaultSchedule_resource
---
info: Cleap.Tests.S5Evidence.predQ.covered: 0 rule applications: ; hand lemmas called: PairRoute.covered_of_pairing_at, defaultSchedule_leaf, defaultSchedule_resource
-/
#guard_msgs in
run_meta Cleap.Bridge.PairGenPins.report [`Cleap.Bridge.LetFuelCall.call5.covered,
  `Cleap.Bridge.S5Guard.call6.covered, `Cleap.Bridge.S5Guard.call6U.covered,
  `Cleap.Tests.S5Evidence.predQ.covered]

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
info: 'Cleap.Std.add.toRef_rec' depends on axioms: [Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Std.add.toRef_rec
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
info: 'Cleap.Bridge.LetFuelCall.call5.covered' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.LetFuelCall.call5.covered
/--
info: 'Cleap.Bridge.LetFuelCall.call5.certified' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.LetFuelCall.call5.certified
/--
info: 'Cleap.Bridge.LetFuelCall.call5.sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.LetFuelCall.call5.sound
/--
info: 'Cleap.Bridge.LetFuelCall.call5.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.LetFuelCall.call5.correct
/--
info: 'Cleap.Bridge.S5Guard.call6.covered' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.S5Guard.call6.covered
/--
info: 'Cleap.Bridge.S5Guard.call6.certified' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.S5Guard.call6.certified
/--
info: 'Cleap.Bridge.S5Guard.call6.sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.S5Guard.call6.sound
/--
info: 'Cleap.Bridge.S5Guard.call6.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.S5Guard.call6.correct
/--
info: 'Cleap.Bridge.S5Guard.call6U.covered' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.S5Guard.call6U.covered
/--
info: 'Cleap.Bridge.S5Guard.call6U.certified' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.S5Guard.call6U.certified
/--
info: 'Cleap.Bridge.S5Guard.call6U.sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.S5Guard.call6U.sound
/--
info: 'Cleap.Bridge.S5Guard.call6U.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.S5Guard.call6U.correct
/--
info: 'Cleap.Tests.S5Evidence.predQ.covered' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Tests.S5Evidence.predQ.covered
/--
info: 'Cleap.Tests.S5Evidence.predQ.certified' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Tests.S5Evidence.predQ.certified
/--
info: 'Cleap.Tests.S5Evidence.predQ.sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Tests.S5Evidence.predQ.sound
/--
info: 'Cleap.Tests.S5Evidence.predQ.correct' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Tests.S5Evidence.predQ.correct
/--
info: 'Cleap.Bridge.PairGenReg.call5_run_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.PairGenReg.call5_run_sound
/--
info: 'Cleap.Bridge.PairGenReg.call6U_only_zero_gen' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.PairGenReg.call6U_only_zero_gen
/--
info: 'Cleap.Bridge.PairGenTests.call5M_obs_two' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms call5M_obs_two


/-! ## atomDbl: a guard inside a fuel-dependent bound term (Fable's atomDbl ruling) -/

/--
info: 'Cleap.Bridge.LetFuelCall.atomDbl.cmpF' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.LetFuelCall.atomDbl.cmpF
/--
info: 'Cleap.Bridge.LetFuelCall.atomDbl.snd' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Cleap.Bridge.LetFuelCall.atomDbl.snd

/-! ## Regressions from Codex's review of PR 147 -/

/-- A choice over a fuel-dependent bound variable: `choice2_mono`'s `MonoTarget` instance is
synthesized. -/
@[logic] def chMono : N := let b : N := free; let x := Cleap.Std.add b b; x <|> x
/--
info: Cleap.Bridge.PairGenTests.chMono.cmpF: 25 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×5, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairLetF.CmpF.letF ×1, Cleap.Bridge.PairRec.CmpF.recNat ×1, Cleap.Bridge.PairComplete.Cmp.var ×5, Cleap.Bridge.PairRecGen.CmpF.succ ×1, Cleap.Bridge.PairComplete.Supp.succ ×2, KicsLean.N.L.Approx.succ ×2, Cleap.Bridge.PairRec.Supp.recL ×1, Cleap.Bridge.PairRoute.CmpF.choice ×1, Cleap.Bridge.PairLetF.LetCmp.of_mono ×1, Cleap.Bridge.PairGenRules.recL_mono_all ×1, Cleap.choice2_mono ×1
Cleap.Bridge.PairGenTests.chMono.snd: 11 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairRec.Snd.recNat ×1, Cleap.Bridge.PairSound.Snd.var ×5, Cleap.Bridge.PairSound.Snd.succ ×1, Cleap.Bridge.PairSound.Snd.choice ×1
reference forms: [Cleap.Std.add.toRef_rec]
-/
#guard_msgs in
#logic_pairing chMono

/-- A dropped argument inside another bound term: its root is not collected. -/
@[logic] def dropIn : N := let x := ign (free : N); N.succ x
/--
info: Cleap.Bridge.PairGenTests.dropIn.cmpF: 9 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairLetF.CmpF.letDrop ×1, Cleap.Bridge.PairLetF.Demandless.nzero ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×2, Cleap.Bridge.PairComplete.Cmp.nzero ×1, Cleap.Bridge.PairComplete.Supp.zero ×1, Cleap.Bridge.PairRecGen.CmpF.succ ×1, Cleap.Bridge.PairComplete.Cmp.var ×1
Cleap.Bridge.PairGenTests.dropIn.snd: 5 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairLetF.Snd.letDrop ×1, Cleap.Bridge.PairSound.Snd.nzero ×1, Cleap.Bridge.PairSound.Snd.succ ×1, Cleap.Bridge.PairSound.Snd.var ×1
reference forms: []
-/
#guard_msgs in
#logic_pairing dropIn

/-- A constructor over a case-bound variable, bound by a `let` at one fuel (`Cmp.letC`). -/
@[logic] def caseLet : N := let a : N := free; match a with
  | .zero => N.zero
  | .succ p => let y := N.succ p; y
/--
info: Cleap.Bridge.PairGenTests.caseLet.cmpF: 13 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×2, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairGenRules.Cmp.caseC ×1, Cleap.Bridge.PairComplete.Cmp.var ×3, Cleap.Bridge.PairComplete.Cmp.nzero ×1, Cleap.Bridge.PairGenRules.Cmp.letC ×1, Cleap.Bridge.PairComplete.Cmp.succ ×1, Cleap.Bridge.PairComplete.Supp.succ ×1
Cleap.Bridge.PairGenTests.caseLet.snd: 9 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×2, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.case ×1, Cleap.Bridge.PairSound.Snd.var ×3, Cleap.Bridge.PairSound.Snd.nzero ×1, Cleap.Bridge.PairSound.Snd.succ ×1
reference forms: [Cleap.Bridge.PairGenTests.caseLet.M1.toRef_case]
-/
#guard_msgs in
#logic_pairing caseLet

/-- An ignored argument inside a case branch, at one fuel (`Cmp.letDrop`). -/
@[logic] def caseDrop : N := let a : N := free; match a with
  | .zero => c5i
  | .succ p => p
/--
info: Cleap.Bridge.PairGenTests.caseDrop.cmpF: 11 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×2, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairGenRules.Cmp.caseC ×1, Cleap.Bridge.PairComplete.Cmp.var ×2, Cleap.Bridge.PairGenRules.Cmp.letDrop ×1, Cleap.Bridge.PairLetF.Demandless.nzero ×1, Cleap.Bridge.PairComplete.Cmp.nzero ×1
Cleap.Bridge.PairGenTests.caseDrop.snd: 7 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.case ×1, Cleap.Bridge.PairSound.Snd.var ×2, Cleap.Bridge.PairLetF.Snd.letDrop ×1, Cleap.Bridge.PairSound.Snd.nzero ×1
reference forms: [Cleap.Bridge.PairGenTests.caseDrop.M1.toRef_case]
-/
#guard_msgs in
#logic_pairing caseDrop

/-- A nested case on the outer case's predecessor (`Cmp.caseC`). -/
@[logic] def caseNest : N := let a : N := free; match a with
  | .zero => N.zero
  | .succ p => (match N.succ p with
    | .zero => N.zero
    | .succ q => q)
/--
info: Cleap.Bridge.PairGenTests.caseNest.cmpF: 14 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×2, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairGenRules.Cmp.caseC ×2, Cleap.Bridge.PairComplete.Cmp.var ×3, Cleap.Bridge.PairComplete.Cmp.nzero ×2, Cleap.Bridge.PairComplete.Cmp.succ ×1, Cleap.Bridge.PairComplete.Supp.succ ×1
Cleap.Bridge.PairGenTests.caseNest.snd: 10 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.case ×2, Cleap.Bridge.PairSound.Snd.var ×3, Cleap.Bridge.PairSound.Snd.nzero ×2, Cleap.Bridge.PairSound.Snd.succ ×1
reference forms: [Cleap.Bridge.PairGenTests.caseNest.M1.toRef_case, Cleap.Bridge.PairGenTests.caseNest.M2.toRef_case]
-/
#guard_msgs in
#logic_pairing caseNest

/-- A nested match that Lean compiles into one matcher with three alternatives, and a successor
branch that ignores its predecessor: matcher shapes outside the case table (`IsCaseL`). -/
@[logic] def caseFlat : N := let a : N := free; match a with
  | .zero => N.zero
  | .succ p => match p with
    | .zero => N.zero
    | .succ q => q
/--
info: Cleap.Bridge.PairGenTests.caseFlat.cmpF: 13 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×2, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.A7Rules.Cmp.caseThree ×1, Cleap.Bridge.PairComplete.Cmp.var ×2, Cleap.Bridge.PairComplete.Cmp.nzero ×2, Cleap.Bridge.A7Rules.Needs.case ×1, Cleap.Bridge.A7Rules.Cmp.knownZero ×1, Cleap.Bridge.A7Rules.Cmp.knownSucc ×1
Cleap.Bridge.PairGenTests.caseFlat.snd: 9 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.A7Rules.Snd.caseThree ×1, Cleap.Bridge.PairSound.Snd.var ×2, Cleap.Bridge.PairSound.Snd.nzero ×2, Cleap.Bridge.A7Rules.Snd.knownZero ×1, Cleap.Bridge.A7Rules.Snd.knownSucc ×1
reference forms: [Cleap.Bridge.PairGenTests.caseFlat.M1.toRef_case]
-/
#guard_msgs in
#logic_pairing caseFlat

end Cleap.Bridge.PairGenTests
