import Cleap.Bridge.PairRoute
import Cleap.Bridge.PathRun
library_module bridge

/-!
# Cleap.Bridge.PairRouteAt: coverage from a pairing at any schedule with its evidence (step B6)

doc/TASK-B6.md B6.5, Y9. `PairRoute.covered_of_cmpF` gives coverage at the reference schedule with
any closer. Here the same route runs at **any** schedule through the run theorem of step B5
(`coversObs_of_run`): the schedule's resource growth, and progress of its solver along a leaf
where the leaf's log is non-empty. Two bridges, one per kind of eligibility:

* `covered_of_pairing_at`: both facts of the schedule;
* `covered_of_pairing_noAtom`: resource growth alone, for a program without atoms at every fuel,
  whose successful paths all have empty logs (`JDerivation.log_noAtom`).

The generator (`#logic_derive_claims q at sch`) applies one of them to the schedule's registered
evidence (`@[logic_schedule_fact]`).
-/

namespace Cleap.Bridge.PairRoute

open KicsLean (Valuation Coherent Supply)
open Cleap.Source (Tm)
open Cleap.Std (N)
open Cleap.Bridge.PairCompleteF (CmpF answersA_completeF)
open Cleap.Bridge.PairComplete (NatOnly)

/-- The common route: a derivation for each observation, carried by the run theorem at `sch`. -/
theorem covered_of_cmpF_run {S : KicsLean.TypingCtx} {e : Tm [] .nat} (sch : KicsLean.ISchedule)
    (hR : Cleap.Bridge.ResourceProgress sch) (P : KicsLean.Refining N.L)
    (hc : CmpF S [] .nil e fun n => (P.run n Supply.root).toRef) (hS : NatOnly S)
    (hG : ∀ n, KicsLean.Simulates.Good [] (P.run n Supply.root))
    (ht : ∀ n, KicsLean.TermTyping.Typed S (P.run n Supply.root))
    (hK : ∀ n σ, KicsLean.KeyCons (β := N) σ (P.run n Supply.root))
    (hL : ∀ n, KicsLean.LegalS S [] (P.run n Supply.root)) {A : Nat}
    (hA : ∀ n, KicsLean.BBranching S (P.run n Supply.root) A)
    (hP : ∀ n σ d br t, KicsLean.JDerivation S (P.run n Supply.root) σ d br t →
      br.log.isEmpty = false → Cleap.Bridge.LeafProgress sch) :
    Cleap.Bridge.Covered S sch e Cleap.Bridge.scalarView P.run := by
  intro v hv
  obtain ⟨b, rfl⟩ := Cleap.Source.Total.exists_ofNat hv.1
  obtain ⟨n, σ, hσ, hw, hs⟩ := answersA_completeF (P := fun n s => (P.run n s).toRef) hc hS hv
  have hs' : KicsLean.BranchTerm.semA σ (P.run n Supply.root) = .value (N.L.ofVal b) := by
    show (KicsLean.BranchTerm.semA σ (P.run n Supply.root).toRef).map _ = _
    have h' : KicsLean.BranchTerm.semA σ (P.run n Supply.root).toRef = .value b := hs
    rw [h']
    rfl
  obtain ⟨d, br, t, hD, hI⟩ := KicsLean.derivation_of_semA_legal (hG n) (ht n) (hK n σ)
    (KicsLean.LegalS.refsLegal (hL n)) hσ hw hs'
  exact Cleap.Bridge.coversObs_of_run (β := N) S sch hR P hG ht (fun m _ => hA m) hD
    (hP n σ d br t hD) hI (by show some _ = some _; rw [enc_ofVal])

/-- **Coverage at a schedule with both facts** (Y9). -/
theorem covered_of_pairing_at {S : KicsLean.TypingCtx} {e : Tm [] .nat} {sch : KicsLean.ISchedule}
    (hR : Cleap.Bridge.ResourceProgress sch) (hP : Cleap.Bridge.LeafProgress sch)
    (P : KicsLean.Refining N.L)
    (hc : CmpF S [] .nil e fun n => (P.run n Supply.root).toRef) (hS : NatOnly S)
    (hG : ∀ n, KicsLean.Simulates.Good [] (P.run n Supply.root))
    (ht : ∀ n, KicsLean.TermTyping.Typed S (P.run n Supply.root))
    (hK : ∀ n σ, KicsLean.KeyCons (β := N) σ (P.run n Supply.root))
    (hL : ∀ n, KicsLean.LegalS S [] (P.run n Supply.root)) {A : Nat}
    (hA : ∀ n, KicsLean.BBranching S (P.run n Supply.root) A) :
    Cleap.Bridge.Covered S sch e Cleap.Bridge.scalarView P.run :=
  covered_of_cmpF_run sch hR P hc hS hG ht hK hL hA fun _ _ _ _ _ _ _ => hP

/-- **Coverage at a schedule with resource growth alone** (Y9, H4): every run without atoms, so every
successful path has an empty log and no solver is consulted. -/
theorem covered_of_pairing_noAtom {S : KicsLean.TypingCtx} {e : Tm [] .nat}
    {sch : KicsLean.ISchedule} (hR : Cleap.Bridge.ResourceProgress sch) (P : KicsLean.Refining N.L)
    (hN : ∀ n, KicsLean.BranchTerm.NoAtom (P.run n Supply.root))
    (hc : CmpF S [] .nil e fun n => (P.run n Supply.root).toRef) (hS : NatOnly S)
    (hG : ∀ n, KicsLean.Simulates.Good [] (P.run n Supply.root))
    (ht : ∀ n, KicsLean.TermTyping.Typed S (P.run n Supply.root))
    (hK : ∀ n σ, KicsLean.KeyCons (β := N) σ (P.run n Supply.root))
    (hL : ∀ n, KicsLean.LegalS S [] (P.run n Supply.root)) {A : Nat}
    (hA : ∀ n, KicsLean.BBranching S (P.run n Supply.root) A) :
    Cleap.Bridge.Covered S sch e Cleap.Bridge.scalarView P.run :=
  covered_of_cmpF_run sch hR P hc hS hG ht hK hL hA fun n _ _ _ _ hD he =>
    absurd ((Cleap.Bridge.JDerivation.log_noAtom S (hN n) hD).symm.trans he) Bool.noConfusion

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.PairRoute.covered_of_pairing_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms covered_of_pairing_at
/-- info: 'Cleap.Bridge.PairRoute.covered_of_pairing_noAtom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms covered_of_pairing_noAtom

end Cleap.Bridge.PairRoute
