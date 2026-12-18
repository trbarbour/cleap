import Cleap.Bridge.S5Call5
import Cleap.Bridge.PairRoute
import Cleap.Tests.S5Evidence

/-!
# Cleap.Bridge.S5Guard: Q26 under a demanded guard, and for a field post (step S5.5: C7, C8, V6)

doc/TASK-S5.md S5.5.

* **The route, once** (`covered_of_cmpF`): for a generated number query whose runs are
  `CmpF`-related to a source term (completeness, fuel chosen after the derivation), the generated
  goodness, typing, key consistency, legality and branching bound give coverage of every
  observation at the default schedule. Soundness of the pairing is not needed for coverage.
* **Two completeness rules with fuel** (`CmpF.choice`, `CmpF.atom`): a choice whose two sides are
  fuel-dependent families, and an atom guard over a fuel-dependent body. They are `Cmp.choice` and
  `Cmp.atom` with the fuel chosen by the side the source takes.
* **C7** (`call6_covered`): `call5`'s recursion under the demanded guard `atom!(b ≤ 3)`, offered
  beside the plain alternative `0`, whose log is empty. Every observation is covered.
* **V6** (`call6U_only_zero`): the same with the guard `b + 1 ≤ 0`, which no number satisfies. The
  plain answer `0` is covered; no candidate of any round of any schedule holds under any valuation
  with an instance other than `0`, so the constrained alternative gives none that holds.
* **C8** (`predQ_covered`): Q26 for `predQ` (`let x := free; match x with | 0 => 0 | p + 1 =>
  small p`, where `small n := atom!(n ≤ 2) &> n`): every observation covered, the field post
  (`x.0 ≤ 2`) legal on its path by the generated `Cleap.Tests.S5Evidence.predQ.legal`.
-/

namespace Cleap.Bridge.S5Guard

open KicsLean (Valuation Coherent ID JDerivation Instance roundI choose)
open Cleap.Source (Obs Val Derives Total Tm Env Var Ctx linVal)
open Cleap.Tests (N)
open Cleap.Tests.AtomSurface (val gn)
open Cleap.Bridge.PVal (pval pval_choice_some btrue btrue_iff pval_ensureL caseL)
open Cleap.Bridge.PairComplete
open Cleap.Bridge.PairSound (relOf linVal_opsVal test_relOf)
open Cleap.Bridge.AtomPairedGen (IsCaseG IsCaseL)
open Cleap.Bridge.PairCompleteF (CmpF answersA_completeF Cmp.toF)
open Cleap.Bridge.PairRoute
open Cleap.Bridge.PairRecGen (addR add_toRef)
open Cleap.Bridge.AtomPairedGen (s₀ toRef_choice2)

/-- `call5`'s body over the hole `[0]`: the bound recursion `b + b`, added to itself. -/
theorem body_cmpF {S : KicsLean.TypingCtx} {R : List (List Nat)} :
    CmpF S ([[0]] ++ R) (.cons (AtomPairedGen.hl 0) .nil) (.let_ LetFuelCall.addVV LetFuelCall.addVV)
      fun n => addR n (LetFuelCall.A5 n) (LetFuelCall.A5 n) :=
  PairLetF.CmpF.letF (A := LetFuelCall.A5) (B := fun j x => addR j x x) []
    (LetFuelCall.addV_cmpF .here .here) (fun h i => PairRecGen.Supp.addR i h.1 h.1)
    (fun _ => LetFuelCall.addV_cmpF .here .here)
    (LetFuelCall.letCmp_add₂ (PairLetF.addR_refines _ _))

/-! ## C7: the recursion under a demanded guard, beside a plain alternative -/

/-- `call5`'s recursion under the demanded guard `b ≤ 3`, or `0` with an empty log. -/
@[logic] def call6 : N :=
  (let b : N := free; atom!(b ≤ 3) &> Cleap.Bridge.LetFuelCall.dbl (Cleap.Tests.Constraints.add b b))
    <|> N.zero

theorem call6_reads : source% call6 =
    .choice (.let_ .free (.guard (.atom .le [(1, .here)] (-3))
      (.let_ LetFuelCall.addVV LetFuelCall.addVV))) .nzero := rfl

/-- The run at fuel `n`: the choice at `[2]` between the guarded recursion over the hole `[0]`
and `0`. -/
theorem call6_toRef (n : Nat) : (call6.L n s₀).toRef =
    Cleap.choice2 (.prog [2]) (fun _ => KicsLean.ensure.L n
      (KicsLean.linAtom (Cleap.Supply.site 1 s₀) .le [(1, AtomPairedGen.hl 0)] (-3))
      (addR n (LetFuelCall.A5 n) (LetFuelCall.A5 n))) (fun _ => .zero) := by
  simp only [call6.L, Cleap.Bridge.LetFuelCall.dbl.L, add_toRef, toRef_choice2,
    Cleap.Tests.Milestone.toRef_hom.ensure_L, _root_.Bool.L.toRef_ofRef]
  rfl

theorem call6_cmpF : CmpF call6.ctx [] .nil (source% call6)
    fun n => (call6.L n KicsLean.Supply.root).toRef := by
  have e : (fun n => (call6.L n KicsLean.Supply.root).toRef) = fun n =>
      Cleap.choice2 (.prog [2]) (fun _ => KicsLean.ensure.L n
        (KicsLean.linAtom (Cleap.Supply.site 1 s₀) .le [(1, AtomPairedGen.hl 0)] (-3))
        (addR n (LetFuelCall.A5 n) (LetFuelCall.A5 n))) (fun _ => .zero) :=
    funext call6_toRef
  rw [e]
  exact CmpF.choice (c := [2]) rfl (by decide)
    (PairChecked.CmpF.let_ [[0]] (Cmp.free (p := [0]) rfl (by decide)) (.hole (by decide))
      (CmpF.atom (rel := .le) (ts := [(1, .here)])
        body_cmpF))
    (PairCompleteF.Cmp.toF (n := 0) (T := fun _ => .zero) Cmp.nzero)

/-- **C7.** Every observation of `call6`'s term is covered at the default schedule: the guarded
recursion's (`4m` for `m ≤ 3`) with the guard in the candidate's log, and the plain `0`. -/
@[logic_capability call6 covered]
theorem call6_covered : Cleap.Bridge.Covered call6.ctx Cleap.Bridge.defaultSchedule
    (source% call6) Cleap.Bridge.scalarView call6.L :=
  covered_of_cmpF call6.R call6_cmpF (by natOnly_tac call6.ctx call6.ctxR) call6.good call6.typed
    call6.keyCons call6.legal call6.bbranching

/-! ## V6: the guard unsatisfiable -/

/-- C7's query with the guard `b + 1 ≤ 0`, which no number satisfies. -/
@[logic] def call6U : N :=
  (let b : N := free; atom!(b + 1 ≤ 0) &> Cleap.Bridge.LetFuelCall.dbl (Cleap.Tests.Constraints.add b b))
    <|> N.zero

theorem call6U_toRef (n : Nat) : (call6U.L n s₀).toRef =
    Cleap.choice2 (.prog [2]) (fun _ => KicsLean.ensure.L n
      (KicsLean.linAtom (Cleap.Supply.site 1 s₀) .le [(1, AtomPairedGen.hl 0)] 1)
      (addR n (LetFuelCall.A5 n) (LetFuelCall.A5 n))) (fun _ => .zero) := by
  simp only [call6U.L, Cleap.Bridge.LetFuelCall.dbl.L, add_toRef, toRef_choice2,
    Cleap.Tests.Milestone.toRef_hom.ensure_L, _root_.Bool.L.toRef_ofRef]
  rfl

theorem call6U_cmpF : CmpF call6U.ctx [] .nil (source% call6U)
    fun n => (call6U.L n KicsLean.Supply.root).toRef := by
  have e : (fun n => (call6U.L n KicsLean.Supply.root).toRef) = fun n =>
      Cleap.choice2 (.prog [2]) (fun _ => KicsLean.ensure.L n
        (KicsLean.linAtom (Cleap.Supply.site 1 s₀) .le [(1, AtomPairedGen.hl 0)] 1)
        (addR n (LetFuelCall.A5 n) (LetFuelCall.A5 n))) (fun _ => .zero) :=
    funext call6U_toRef
  rw [e]
  exact CmpF.choice (c := [2]) rfl (by decide)
    (PairChecked.CmpF.let_ [[0]] (Cmp.free (p := [0]) rfl (by decide)) (.hole (by decide))
      (CmpF.atom (rel := .le) (ts := [(1, .here)])
        body_cmpF))
    (PairCompleteF.Cmp.toF (n := 0) (T := fun _ => .zero) Cmp.nzero)

/-- **V6, the plain answer covered.** -/
theorem call6U_covered : Cleap.Bridge.Covered call6U.ctx Cleap.Bridge.defaultSchedule
    (source% call6U) Cleap.Bridge.scalarView call6U.L :=
  covered_of_cmpF call6U.R call6U_cmpF (by natOnly_tac call6U.ctx call6U.ctxR) call6U.good
    call6U.typed call6U.keyCons call6U.legal call6U.bbranching

/-- The source observes `0`. -/
theorem call6U_obs_zero : Obs (source% call6U) (Val.ofNat 0) :=
  ⟨Total.ofNat 0, .choiceR .nzero⟩

/-- The run's joint meaning is `0` whenever it is a value: the guard is false at every `σ`. -/
theorem call6U_semA {n w : Nat} {σ : Valuation}
    (h : KicsLean.N.L.semA σ (call6U.L n KicsLean.Supply.root).toRef = .value w) : w = 0 := by
  have hp := (Cleap.Bridge.PVal.pval_iff σ _ w).mp h
  rw [call6U_toRef] at hp
  rcases Cleap.Bridge.PVal.pval_choice2 σ (.prog [2]) _ _ with e | e | e <;> rw [e] at hp
  · rw [pval_ensureL _ n _ (KicsLean.linAtom_holeFree _ _ _ _)] at hp
    have hb : btrue σ (KicsLean.linAtom (Cleap.Supply.site 1 s₀) .le
        [(1, AtomPairedGen.hl 0)] 1) = false := by
      cases hbt : btrue σ (KicsLean.linAtom (Cleap.Supply.site 1 s₀) .le
          [(1, AtomPairedGen.hl 0)] 1) with
      | false => rfl
      | true =>
        obtain ⟨-, s', hs', ht⟩ := (KicsLean.linAtom_semA _ _ _ _ _ true).mp ((btrue_iff _ _).mp hbt)
        exfalso
        simp only [KicsLean.opsVal] at hs'
        split at hs'
        · rename_i hv
          cases hs'
          cases hv
          simp only [KicsLean.LinAtom.relHolds, decide_eq_true_eq] at ht
          omega
        · cases hs'
    rw [if_neg (by rw [hb]; decide)] at hp
    exact absurd hp.symm (LetFuelCall.ofNat_ne_bot)
  · exact Cleap.Source.Val.ofNat_injective hp.symm
  · exact absurd hp.symm LetFuelCall.ofNat_ne_bot

/-- **V6, the constrained alternative gives no candidate that holds.** At every index of every
schedule and every fee slice, a candidate of `call6U` that holds under `σ` has only `0` as an
instance: the soundness of the search and the guard's falsity. -/
theorem call6U_only_zero (slice : Nat) (sch : KicsLean.ISchedule) (j : Nat) {σ : Valuation}
    {c : KicsLean.Candidate N.L} (hc : c ∈ (roundI call6U.ctx slice sch call6U.R.run j).candidates)
    (hH : c.answer.branch.Holds call6U.ctx σ) {w : N} (hI : Instance σ c.answer.value w) :
    w = N.L.ofVal 0 := by
  have hs := KicsLean.searchP_sound (β := N) _ (call6U.good _) (call6U.typed _) hc hH hI
  change (KicsLean.BranchTerm.semA σ (call6U.L _ s₀).toRef).map _ = _ at hs
  obtain ⟨w', hw, he⟩ := KicsLean.Transport.Sem.map_eq_value hs
  obtain rfl := call6U_semA hw
  rw [← he]; rfl

/-! ## C8: Q26 for `predQ`, the field post legal on its path -/


theorem predQ_case : IsCaseG Cleap.Tests.S5Evidence.predQ.M1.G :=
  ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem predQ_caseL : IsCaseL Cleap.Tests.S5Evidence.predQ.M1.L Cleap.Tests.S5Evidence.predQ.M1.G :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem predQ_reads : source% Cleap.Tests.S5Evidence.predQ = .let_ .free (.caseNat (.var .here) .nzero
    (.let_ (.var .here) (.guard (.atom .le [(1, .here)] (-2)) (.var .here)))) := rfl

theorem predQ_cmp (n : Nat) :
    Cmp Cleap.Tests.S5Evidence.predQ.ctx [] .nil (source% Cleap.Tests.S5Evidence.predQ) (Cleap.Tests.S5Evidence.predQ.L (n + 1) s₀).toRef := by
  simp only [Cleap.Tests.S5Evidence.predQ.L, Cleap.Tests.S5Evidence.small.L, Cleap.Tests.Milestone.toRef_hom.ensure_L, _root_.Bool.L.toRef_ofRef,
    predQ_caseL.toRef predQ_case, N.L.toRef_ofRef]
  exact Cmp.let_ [[0]] (Cmp.free (p := [0]) rfl (by decide)) (.hole (by decide))
    (Cmp.case [] (Cmp.var .here) (.hole (by decide)) Cmp.nzero
      (fun _ => Cmp.letVar .here (Cmp.atom (Cmp.var .here))))

/-- `predQ`'s typing context has number roots only (the callee `small` adds no site). -/
theorem predQ_natOnly : NatOnly Cleap.Tests.S5Evidence.predQ.ctx := by
  intro p s h
  simp only [Cleap.Tests.S5Evidence.predQ.ctx, Cleap.Tests.S5Evidence.predQ.ctxR] at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · simp only [Cleap.Tests.S5Evidence.small.ctxR] at h
      repeat' (first | (cases h; done) | (cases h; rfl) | split at h)
    · cases h

/-- **C8, Q26 for `predQ`.** Every observation (`0`, from `x = 0`, and `0`, `1`, `2`, from
`x = p + 1` with the field post `p ≤ 2`) is covered at the default schedule. The field post's
legality on its path is the generated `Cleap.Tests.S5Evidence.predQ.legal`; nothing is evaluated at a fixed fuel. -/
@[logic_capability Cleap.Tests.S5Evidence.predQ covered]
theorem predQ_covered : Cleap.Bridge.Covered Cleap.Tests.S5Evidence.predQ.ctx Cleap.Bridge.defaultSchedule
    (source% Cleap.Tests.S5Evidence.predQ) Cleap.Bridge.scalarView Cleap.Tests.S5Evidence.predQ.L :=
  covered_of_cmpF Cleap.Tests.S5Evidence.predQ.R (PairCompleteF.Cmp.toF (n := 1) (predQ_cmp 0))
    predQ_natOnly Cleap.Tests.S5Evidence.predQ.good Cleap.Tests.S5Evidence.predQ.typed Cleap.Tests.S5Evidence.predQ.keyCons Cleap.Tests.S5Evidence.predQ.legal
    Cleap.Tests.S5Evidence.predQ.bbranching

/-! ## Pins -/

/-- info: 'Cleap.Bridge.S5Guard.call6_covered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms call6_covered
/-- info: 'Cleap.Bridge.S5Guard.call6U_covered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms call6U_covered
/-- info: 'Cleap.Bridge.S5Guard.call6U_only_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms call6U_only_zero
/-- info: 'Cleap.Bridge.S5Guard.predQ_covered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms predQ_covered
/--
info: Cleap.Bridge.S5Guard.call6: program Cleap.Bridge.S5Guard.call6.L; typing context: generated (Cleap.Bridge.S5Guard.call6.ctx); reading: joint (`Cleap.Bridge.S5Guard.call6.L` may post an atom)
  certified: not registered
  covered: Cleap.Bridge.S5Guard.call6_covered; specification: the reader's term `source% Cleap.Bridge.S5Guard.call6` with the registered encoding; observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.defaultSchedule; threshold: per observation and fee slice; reading: joint (`Cleap.Bridge.S5Guard.call6.L` may post an atom); evidence by hand: [Cleap.Bridge.S5Guard.call6_covered, Cleap.Bridge.PairRoute.covered_of_cmpF, Cleap.Bridge.S5Guard.call6_cmpF, Cleap.Bridge.instFaithfulNNat, Cleap.Bridge.S5Guard.call6_toRef, Cleap.Bridge.PairRoute.CmpF.choice, Cleap.Bridge.PairChecked.CmpF.let_, Cleap.Bridge.PairComplete.Cmp.free, Cleap.Bridge.PairRoute.CmpF.atom, Cleap.Bridge.S5Guard.body_cmpF, Cleap.Bridge.PairCompleteF.Cmp.toF, Cleap.Bridge.PairComplete.Cmp.nzero, Cleap.Bridge.PairLetF.CmpF.letF, Cleap.Bridge.LetFuelCall.addV_cmpF, Cleap.Bridge.PairRecGen.Supp.addR, Cleap.Bridge.LetFuelCall.letCmp_add₂, Cleap.Bridge.PairLetF.addR_refines, Cleap.Bridge.AtomPairedGen.toRef_choice2, Cleap.Tests.Milestone.toRef_hom, Cleap.Bridge.PairRecGen.add_toRef]; generated: [Cleap.Bridge.S5Guard.call6.R, Cleap.Bridge.S5Guard.call6.good, Cleap.Bridge.S5Guard.call6.typed, Cleap.Bridge.S5Guard.call6.keyCons, Cleap.Bridge.S5Guard.call6.legal, Cleap.Bridge.S5Guard.call6.bbranching, Bool.L.toRef_ofRef]; kind: a theorem about this query; axioms: propext + Quot.sound
  sound: not registered
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation, not registered
-/
#guard_msgs in
#logic_record call6
/--
info: Cleap.Tests.S5Evidence.predQ: program Cleap.Tests.S5Evidence.predQ.L; typing context: generated (Cleap.Tests.S5Evidence.predQ.ctx); reading: joint (`Cleap.Tests.S5Evidence.small.L` may post an atom)
  certified: not registered
  covered: Cleap.Bridge.S5Guard.predQ_covered; specification: the reader's term `source% Cleap.Tests.S5Evidence.predQ` with the registered encoding; observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.defaultSchedule; threshold: per observation and fee slice; reading: joint (`Cleap.Tests.S5Evidence.small.L` may post an atom); evidence by hand: [Cleap.Bridge.S5Guard.predQ_covered, Cleap.Bridge.PairRoute.covered_of_cmpF, Cleap.Bridge.PairCompleteF.Cmp.toF, Cleap.Bridge.S5Guard.predQ_cmp, Cleap.Bridge.S5Guard.predQ_natOnly, Cleap.Bridge.instFaithfulNNat, Cleap.Bridge.AtomPairedGen.IsCaseL.toRef, Cleap.Bridge.S5Guard.predQ_caseL, Cleap.Bridge.S5Guard.predQ_case, Cleap.Tests.Milestone.toRef_hom, Cleap.Bridge.PairComplete.Cmp.let_, Cleap.Bridge.PairComplete.Cmp.free, Cleap.Bridge.PairComplete.Cmp.case, Cleap.Bridge.PairComplete.Cmp.var, Cleap.Bridge.PairComplete.Cmp.nzero, Cleap.Bridge.PairRoute.Cmp.letVar, Cleap.Bridge.PairComplete.Cmp.atom]; generated: [Cleap.Tests.S5Evidence.predQ.R, Cleap.Tests.S5Evidence.predQ.good, Cleap.Tests.S5Evidence.predQ.typed, Cleap.Tests.S5Evidence.predQ.keyCons, Cleap.Tests.S5Evidence.predQ.legal, Cleap.Tests.S5Evidence.predQ.bbranching, Bool.L.toRef_ofRef, Cleap.Tests.N.L.toRef_ofRef]; kind: a theorem about this query; axioms: propext + Quot.sound
  sound: not registered
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation, not registered
-/
#guard_msgs in
#logic_record Cleap.Tests.S5Evidence.predQ

end Cleap.Bridge.S5Guard
