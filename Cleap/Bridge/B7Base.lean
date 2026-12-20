import Cleap.Bridge.PairGenReg
import Cleap.Bridge.ClaimsTests
import Cleap.Bridge.PathRun
import Cleap.Bridge.B6Tests
-- These tests pin the long reports (step U1.3: the short mode is the default).
set_option cleap.messages.long true

/-!
# Cleap.Bridge.B7Base: a query for the naming tests, and the transfer counterexample (step B7)

doc/TASK-B7.md. `b7q` is the query whose claims `Cleap.Bridge.B7Names` (both `fast` schedules in
scope) and `Cleap.Bridge.B7NamesOne` (only one) derive at a schedule other than its stated one
(O1, O2). Its pairing is generated here, once, so both modules derive from the same evidence.

**H3** (Y3: credit alone doesn't transfer leaf progress): `unknownDoubled` has twice the default's
credit, fuel and nodes at every stage and the solver that always answers unknown. Its resources grow
(H1, from the default's), and it has no leaf progress.
-/

open Cleap.Tests (N)
open Cleap.Std.N

namespace Cleap.Bridge.B7Base

/-- A query without atoms. -/
@[logic] def b7q : N := let x : N := free; N.succ (N.succ x)

/--
info: Cleap.Bridge.B7Base.b7q.cmpF: 8 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×2, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairRecGen.CmpF.succ ×2, Cleap.Bridge.PairComplete.Cmp.var ×1
Cleap.Bridge.B7Base.b7q.snd: 5 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.succ ×2, Cleap.Bridge.PairSound.Snd.var ×1
reference forms: []
-/
#guard_msgs in
#logic_pairing b7q

/-! ## H3: credit alone doesn't carry leaf progress -/

/-- The default schedule's stages, doubled, with the always-unknown solver. -/
def unknownDoubled : KicsLean.ISchedule :=
  ⟨fun j => ⟨2 * (Cleap.Bridge.defaultSchedule.stage j).fuel,
    2 * (Cleap.Bridge.defaultSchedule.stage j).nodes,
    2 * (Cleap.Bridge.defaultSchedule.stage j).credit⟩, fun _ => KicsLean.unknownSolver⟩

/-- It dominates the default in fuel and nodes from index 0 on. -/
theorem unknownDoubled_dominates :
    Cleap.Bridge.EventuallyDominates Cleap.Bridge.defaultSchedule unknownDoubled :=
  ⟨0, fun _ _ => ⟨Nat.le_mul_of_pos_left _ (by decide), Nat.le_mul_of_pos_left _ (by decide)⟩⟩

/-- **H3, first half**: its resources grow (H1). -/
theorem unknownDoubled_resource : Cleap.Bridge.ResourceProgress unknownDoubled :=
  Cleap.Bridge.defaultSchedule_resource.mono unknownDoubled_dominates

/-- It has at least the default's credit at every stage. -/
theorem unknownDoubled_credit (j : Nat) :
    (Cleap.Bridge.defaultSchedule.stage j).credit ≤ (unknownDoubled.stage j).credit :=
  Nat.le_mul_of_pos_left _ (by decide)

/-- **H3, second half**: it has no leaf progress, although its credit dominates the default's,
which has. -/
theorem unknownDoubled_no_leaf : ¬ Cleap.Bridge.LeafProgress unknownDoubled := by
  intro h
  obtain ⟨J, hJ⟩ := h 1 0 0 _ (by decide) (by simp) Cleap.Bridge.trivial_store
  obtain ⟨m, hm⟩ := hJ J (Nat.le_refl _) _ (Nat.le_refl _)
  simp [unknownDoubled, KicsLean.Linear.solve, KicsLean.solveW_unknown, List.findSome?,
    KicsLean.Linear.Leaf.modelOf] at hm

/-- **H3, pinned**: domination in credit (and in fuel and nodes) does not carry leaf progress; the
missing premise of `LeafProgress.transfer` is the solver's (`SolverCarries`). -/
theorem credit_alone_fails :
    Cleap.Bridge.LeafProgress Cleap.Bridge.defaultSchedule ∧
      (∀ j, (Cleap.Bridge.defaultSchedule.stage j).credit ≤ (unknownDoubled.stage j).credit) ∧
      Cleap.Bridge.ResourceProgress unknownDoubled ∧ ¬ Cleap.Bridge.LeafProgress unknownDoubled :=
  ⟨Cleap.Bridge.defaultSchedule_leaf, unknownDoubled_credit, unknownDoubled_resource,
    unknownDoubled_no_leaf⟩

/-- So the unknown solver doesn't carry the reference solver's success. -/
theorem unknown_not_carries :
    ¬ ∀ j, Cleap.Bridge.SolverCarries (Cleap.Bridge.defaultSchedule.solver j)
      KicsLean.unknownSolver :=
  fun h => unknownDoubled_no_leaf
    (Cleap.Bridge.defaultSchedule_leaf.transfer 0 (fun j _ => unknownDoubled_credit j)
      (fun j _ => h j))

/-- **H2, the instance**: step B6's doubled schedule gets leaf progress by transfer. -/
example : Cleap.Bridge.LeafProgress Cleap.Bridge.B6Tests.doubledSchedule :=
  Cleap.Bridge.defaultSchedule_leaf.mono_sameSolver 0
    (fun _ _ => Nat.le_mul_of_pos_left _ (by decide)) (fun _ _ => rfl)

/-! ## O3: a classification that is wrong (hand-built)

`b7atom` posts an atom, and the reader classifies it as joint. Here its classification is overwritten
by hand to binding. The generator then attempts `b7atom.noAtom`, the structural proof fails at the
guard over the atom, and coverage at a schedule with resource growth only is unavailable, naming the
missing proof. The classification proved nothing (Y2). -/

@[logic] def b7atom : N := let b : N := free; atom!(b ≤ 3) &> b

/--
info: Cleap.Bridge.B7Base.b7atom.cmpF: 7 rule applications: Cleap.Bridge.PairGenRules.CmpF.letC ×1, Cleap.Bridge.PairCompleteF.Cmp.toF ×2, Cleap.Bridge.PairComplete.Cmp.free ×1, Cleap.Bridge.PairComplete.Supp.hole ×1, Cleap.Bridge.PairRoute.CmpF.atom ×1, Cleap.Bridge.PairComplete.Cmp.var ×1
Cleap.Bridge.B7Base.b7atom.snd: 6 rule applications: Cleap.Bridge.PairSound.Snd.let_ ×1, Cleap.Bridge.PairSound.Snd.free ×1, Cleap.Bridge.PairSound.Snd.atom ×1, Cleap.Bridge.PairSound.OpsRel.cons ×1, Cleap.Bridge.PairSound.OpsRel.nil ×1, Cleap.Bridge.PairSound.Snd.var ×1
reference forms: []
-/
#guard_msgs in
#logic_pairing b7atom

open Lean Elab Command in
/-- A deliberately wrong classification, written by hand. -/
elab "#b7_misclassify " q:ident : command => do
  let q ← liftTermElabM <| realizeGlobalConstNoOverloadWithInfo (mkIdentFrom q (q.getId ++ `L))
  modifyEnv fun env => Cleap.Meta.readingExt.addEntry env (q.getPrefix, .binding)

#b7_misclassify b7atom

/--
info: #logic_derive_claims Cleap.Bridge.B7Base.b7atom at Cleap.Bridge.ClaimsTests.unknownSched:
  Cleap.Bridge.B7Base.b7atom.certified: added, registered as `certified`
  Cleap.Bridge.B7Base.b7atom.sound: added, registered as `sound`
  Cleap.Bridge.B7Base.b7atom.covered_at.Cleap.Bridge.ClaimsTests.unknownSched: absent (the schedule `Cleap.Bridge.ClaimsTests.unknownSched` has no registered progress of its solver along a leaf (`Cleap.Bridge.LeafProgress`) (`@[logic_schedule_fact]`; without leaf progress, `Cleap.Bridge.B7Base.b7atom.noAtom` would do; the reader classifies the program as binding, but the generated proof `Cleap.Bridge.B7Base.b7atom.noAtom` failed: #logic_pairing: the program posts an atom (a guard over an atom):
  KicsLean.ensure.L n✝
    (KicsLean.linAtom (Supply.site 1 KicsLean.Supply.root) KicsLean.LinRel.le
      [(Int.ofNat 1, KicsLean.N.L.hole (KicsLean.ID.prog (Supply.site 0 KicsLean.Supply.root)))] (Int.negSucc 2))
    (KicsLean.N.L.hole (KicsLean.ID.prog (Supply.site 0 KicsLean.Supply.root)))))
  Cleap.Bridge.B7Base.b7atom.correct_at.Cleap.Bridge.ClaimsTests.unknownSched: absent (needs all three claims)
-/
#guard_msgs in
#logic_derive_claims b7atom at Cleap.Bridge.ClaimsTests.unknownSched

-- No `b7atom.noAtom` was added.
run_cmd do
  if (← Lean.getEnv).contains `Cleap.Bridge.B7Base.b7atom.noAtom then
    throwError "b7atom.noAtom exists"

/-- info: 'Cleap.Bridge.B7Base.credit_alone_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms credit_alone_fails

end Cleap.Bridge.B7Base
