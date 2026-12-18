import Cleap.Bridge.LetFuelCall
import Cleap.Bridge.T6Run
import KicsLean.Derive
import KicsLean.StoreBuilt
import Cleap.Meta.Capability

/-!
# Cleap.Bridge.S5Call5: Q26 for `call5` (step S5.4: C6, V5, V7)

doc/TASK-S5.md S5.4. `call5` binds an unknown `b`, computes `b + b` by a recursion that narrows
`b`, and doubles that value: it observes exactly the multiples of four (`call5_obs`). Its run at
fuel `n` is the reference `addR n (A5 n) (A5 n)`, which reaches a value of `b` only below `n`
(`addR_hole_total`): the fuel a derivation needs grows with the observation.

**C6** follows S4's route for `t6` (`Cleap.Bridge.T6Run`), with every premise of the derivation
generated, at the fuel the pairing finds:

1. **The valuation and the fuel, from the source side**: `call5_paired` (completeness) turns an
   observation `4m` into a fuel `n`, a coherent well-typed `σ`, and the joint meaning `4m` of
   `call5` at fuel `n` under `σ`. The fuel is not chosen here; it depends on `m` (V5).
2. **The path, by T8** (`derivation_of_semA_legal`): goodness, typing, key consistency and
   legality generated at every fuel (`call5.good`, `call5.typed`, `call5.keyCons`,
   `call5.legal`, the last through `LegalS.refsLegal`). Nothing is evaluated at a fixed fuel.
3. **The run**: `coversObs_of_derivation` (rounds and stopping) with the generated bound
   `call5.bbranching`.

`call5_covered` is registered as `call5`'s `covered` capability, over the reader's term with the
registered encoding. **V5**: every fuel at which the run gives `4m` exceeds `m` (`call5_fuel_gt`),
so the derivations of two observations of different size have different fuels: `0` is derived at
fuel `1`, and every derivation of `8` from `call5_derivation` has fuel at least `3`. **V7**: the
mutant that allocates the unknown inside each copy of the duplicated argument answers `2`, which
`call5` does not observe, so it is not paired with `call5`'s term.
-/

namespace Cleap.Bridge.S5Call5

open KicsLean (Valuation Coherent ID JDerivation Instance)
open Cleap.Source (Obs Val Derives Total)
open Cleap.Bridge.LetFuelCall
open Cleap.Bridge.PairRecGen (addR)
open Cleap.Bridge.PVal (pval)
open Cleap.Bridge.PairComplete (encNat_eq)

/-! ## C6: from an observation to a derivation, at the fuel the pairing finds -/

/-- The joint meaning of the reference run, read through the lifted term. -/
theorem call5_semA_lift {n w : Nat} {σ : Valuation}
    (h : KicsLean.N.L.semA σ (call5.L n KicsLean.Supply.root).toRef = .value w) :
    KicsLean.BranchTerm.semA σ (call5.L n KicsLean.Supply.root) =
      .value (Cleap.Tests.N.L.ofVal w) := by
  show (KicsLean.BranchTerm.semA σ (call5.L n KicsLean.Supply.root).toRef).map _ = _
  have h' : KicsLean.BranchTerm.semA σ (call5.L n KicsLean.Supply.root).toRef = .value w := h
  rw [h']
  rfl

/-- **From the source to a derivation.** An observation `v` of `call5`'s term gives a fuel `n`, a
coherent well-typed `σ`, and a joint derivation of `call5` at fuel `n` under `σ` whose value has
an instance encoding `v`. Every premise of the derivation is generated. -/
theorem call5_derivation {v : Val .nat} (h : Obs (source% call5) v) :
    ∃ n σ w, Coherent σ ∧ KicsLean.N.L.semA σ (call5.L n KicsLean.Supply.root).toRef = .value w ∧
      AtomPaired.encNat w = v ∧
      ∃ d br t, JDerivation call5.ctx (call5.R.run n KicsLean.Supply.root) σ d br t ∧
        Instance σ t (Cleap.Tests.N.L.ofVal w) := by
  obtain ⟨m, rfl⟩ := (call5_obs v).mp h
  have ho : Obs (source% call5) (AtomPaired.encNat ((m + m) + (m + m))) := by
    rw [encNat_eq]; exact h
  obtain ⟨n, σ, hc, hw, hs⟩ := (call5_paired _).mp ho
  obtain ⟨d, br, t, hD, hI⟩ := KicsLean.derivation_of_semA_legal (call5.good n) (call5.typed n)
    (call5.keyCons n σ) (KicsLean.LegalS.refsLegal (call5.legal n)) hc hw (call5_semA_lift hs)
  exact ⟨n, σ, _, hc, hs, encNat_eq _, d, br, t, hD, hI⟩

/-- **C6, Q26 for `call5`.** For every observation `v` of `call5`'s term, with no other
hypothesis: at every fee slice there is a valuation under which every round of the reference
schedule from some stage on has a witnessed candidate that holds and whose value has an instance
encoding `v`; and, with stopping on, every run from some stage on shows such a candidate in its
stream or ends at an exhaustive snapshot with one. -/
@[logic_capability call5 covered]
theorem call5_covered : Cleap.Bridge.Covered call5.ctx Cleap.Bridge.defaultSchedule
    (source% call5) Cleap.Bridge.scalarView call5.L := by
  intro v hv
  obtain ⟨n, σ, w, _, _, hv', d, br, t, hD, hI⟩ := call5_derivation hv
  exact Cleap.Bridge.coversObs_of_derivation (β := Cleap.Tests.N) call5.ctx KicsLean.Linear.intervalCloser call5.R
    call5.good call5.typed (fun m _ => call5.bbranching m) hD hI
    (by
      show some _ = some v
      rw [Cleap.Bridge.T6Run.enc_ofVal, ← encNat_eq, hv'])

/-- **Certified**, from the generated goodness and typing. -/
@[logic_capability call5 certified]
theorem call5_certified : Cleap.Bridge.Certified call5.ctx call5.L :=
  Cleap.Bridge.Certified.of_good_typed call5.good call5.typed

/-! ## V5: the fuel grows with the observation -/

/-- **The fuel bound.** At any fuel `n` and any coherent `σ`, a value of `call5`'s run is
`(m + m) + (m + m)` for a value `m < n` of the unknown: the bound recursion narrows `b` one level
per unit of fuel. -/
theorem call5_fuel_gt {n w : Nat} {σ : Valuation} (hσ : Coherent σ)
    (h : KicsLean.N.L.semA σ (call5.L n KicsLean.Supply.root).toRef = .value w) :
    ∃ m, m < n ∧ w = (m + m) + (m + m) := by
  have hp : pval σ (addR n (A5 n) (A5 n)) = Val.ofNat w := by
    rw [← call5_toRef]; exact (Cleap.Bridge.PVal.pval_iff σ _ w).mp h
  -- the body `a + a` over the bound value
  have hd : Derives (.cons (pval σ (A5 n)) .nil) addVV (pval σ (addR n (A5 n) (A5 n))) :=
    addV_snd hσ n rfl rfl
  rw [hp] at hd
  obtain ⟨x, y, hx, hy, ew⟩ := Cleap.Source.Recursion.add_total hd (Total.ofNat w)
  obtain rfl := Cleap.Source.Val.ofNat_injective ew
  have lx : Val.ofNat x ⊑ pval σ (A5 n) := Derives.var_iff.mp hx
  have ly : Val.ofNat y ⊑ pval σ (A5 n) := Derives.var_iff.mp hy
  obtain rfl := ofNat_le_same lx ly
  have ea : pval σ (A5 n) = Val.ofNat x := ((Total.ofNat x).le_eq lx).symm
  obtain ⟨m, c, hm, hi, hq, rfl⟩ := addR_hole_total hσ n _ x ea
  have : c = m := Cleap.Source.Val.ofNat_injective (hq.symm.trans hi)
  subst this
  exact ⟨c, hm, rfl⟩

/-- **V5, two observations of different size.** The derivation of `call5_derivation` for `8` has
fuel at least `3`; the observation `0` is derived at fuel `1`, where no derivation of `8` exists.
Neither fuel is chosen by the theorem that derives it. -/
theorem call5_v5 :
    (∀ n σ w, Coherent σ → KicsLean.N.L.semA σ (call5.L n KicsLean.Supply.root).toRef = .value w →
      AtomPaired.encNat w = Val.ofNat 8 → 3 ≤ n) ∧
    (∃ σ, Coherent σ ∧ KicsLean.WellTypedValuation call5.ctx σ ∧
      KicsLean.N.L.semA σ (call5.L 1 KicsLean.Supply.root).toRef = .value 0) ∧
    (∀ σ w, Coherent σ → KicsLean.N.L.semA σ (call5.L 1 KicsLean.Supply.root).toRef = .value w →
      w = 0) := by
  refine ⟨fun n σ w hσ hs he => ?_, ⟨_, AtomPaired.coherent_val _,
    PairComplete.wellTyped_val (PairComplete.rootsOK_zero (by natOnly_tac call5.ctx call5.ctxR)),
    by decide +kernel⟩, fun σ w hσ hs => ?_⟩
  · obtain ⟨m, hm, rfl⟩ := call5_fuel_gt hσ hs
    rw [encNat_eq] at he
    have := Cleap.Source.Val.ofNat_injective he
    omega
  · obtain ⟨m, hm, rfl⟩ := call5_fuel_gt hσ hs
    omega

/-- **V5 through C6.** Any derivation that `call5_derivation` gives for the observation `8` is at
fuel at least `3`. -/
theorem call5_derivation_eight_fuel :
    ∀ n σ w, Coherent σ → KicsLean.N.L.semA σ (call5.L n KicsLean.Supply.root).toRef = .value w →
      AtomPaired.encNat w = Val.ofNat 8 → 3 ≤ n :=
  call5_v5.1

/-! ## V7: the mutant that allocates in the duplicated argument -/

/-- **The mutant** (`call4M`'s shape): the unknown is bound inside each copy of the duplicated
argument, so the two copies may take different values. -/
@[logic] def call5M : Cleap.Tests.N :=
  Cleap.Tests.Constraints.add
    (let b : Cleap.Tests.N := free; Cleap.Tests.Constraints.add b b)
    (let b : Cleap.Tests.N := free; Cleap.Tests.Constraints.add b b)

/-- The mutant answers `2`: the first copy's unknown is `0`, the second's `1`. -/
theorem call5M_answers_two :
    KicsLean.answersA call5M.ctx (fun n s => (call5M.L n s).toRef) 2 :=
  ⟨3, Cleap.Tests.AtomSurface.val (PairComplete.upd (fun _ => Cleap.Tests.AtomSurface.gn 0) [1]
      (Cleap.Tests.AtomSurface.gn 1)), AtomPaired.coherent_val _,
    PairComplete.wellTyped_val ((PairComplete.rootsOK_zero
      (by natOnly_tac call5M.ctx call5M.ctxR)).upd_data rfl 1),
    by decide +kernel⟩

/-- **V7.** The mutant is not paired with `call5`'s term: it answers `2`, which `call5` does not
observe. So no coverage of `call5`'s observations follows for it from the pairing route. -/
theorem call5M_unpaired : ¬ AtomPaired.SourceLevelA call5M.ctx (source% call5) AtomPaired.encNat
    fun n s => (call5M.L n s).toRef := fun h => by
  have ho := (h 2).mpr call5M_answers_two
  rw [encNat_eq, call5_obs] at ho
  obtain ⟨m, e⟩ := ho
  have := Cleap.Source.Val.ofNat_injective e
  omega

/-! ## Pins -/

/-- info: 'Cleap.Bridge.S5Call5.call5_covered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms call5_covered
/-- info: 'Cleap.Bridge.S5Call5.call5_v5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms call5_v5
/-- info: 'Cleap.Bridge.S5Call5.call5M_unpaired' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms call5M_unpaired
/--
info: Cleap.Bridge.LetFuelCall.call5: program Cleap.Bridge.LetFuelCall.call5.L; typing context: generated (Cleap.Bridge.LetFuelCall.call5.ctx); reading: binding
  certified: Cleap.Bridge.S5Call5.call5_certified; scope: every witnessed entry, at every schedule, stopping mode, list of indices and fee slice; typed certification: the conjunction with typing (`Cleap.Bridge.LetFuelCall.call5.typed`, generated); evidence by hand: [Cleap.Bridge.S5Call5.call5_certified]; generated: [Cleap.Bridge.LetFuelCall.call5.good, Cleap.Bridge.LetFuelCall.call5.typed]; kind: an instance of the universal theorem `Cleap.Bridge.Certified.of_good_typed` at `Cleap.Bridge.LetFuelCall.call5.good`, `Cleap.Bridge.LetFuelCall.call5.typed`; counts: generated 2, reusable 0, by hand for the query 0, registration by hand 1; axioms: propext + Quot.sound; typed certification axioms (with `Cleap.Bridge.LetFuelCall.call5.typed`): propext + Quot.sound
  covered: Cleap.Bridge.S5Call5.call5_covered; specification: the reader's term `source% Cleap.Bridge.LetFuelCall.call5` with the registered encoding; observations: every observation of the specification (a universal statement); schedule: Cleap.Bridge.defaultSchedule (closer: KicsLean.Linear.intervalCloser); threshold: per observation and fee slice; reading: binding; evidence by hand: [Cleap.Bridge.S5Call5.call5_covered, Cleap.Bridge.instFaithfulNNat, Cleap.Bridge.S5Call5.call5_derivation, Cleap.Bridge.T6Run.enc_ofVal, Cleap.Bridge.PairComplete.encNat_eq, Cleap.Bridge.LetFuelCall.call5_obs, Cleap.Bridge.LetFuelCall.call5_paired, Cleap.Bridge.S5Call5.call5_semA_lift, Cleap.Bridge.PairCompleteF.paired_ofF, Cleap.Bridge.LetFuelCall.call5_snd, Cleap.Bridge.LetFuelCall.call5_cmpF, Cleap.Bridge.LetFuelCall.call5_toRef, Cleap.Bridge.PairChecked.CmpF.let_, Cleap.Bridge.PairComplete.Cmp.free, Cleap.Bridge.PairLetF.CmpF.letF, Cleap.Bridge.LetFuelCall.addV_cmpF, Cleap.Bridge.PairRecGen.Supp.addR, Cleap.Bridge.LetFuelCall.letCmp_add₂, Cleap.Bridge.PairLetF.addR_refines, Cleap.Bridge.PairLetF.LetCmp.of_mono, Cleap.Bridge.PairLetF.addR_mono₂, Cleap.Bridge.PairRec.CmpF.recNat, Cleap.Bridge.PairComplete.Cmp.var, Cleap.Bridge.LetFuelCall.suppEnv_get, Cleap.Bridge.PairCompleteF.Cmp.toF, Cleap.Bridge.PairRecGen.CmpF.succ, Cleap.Bridge.PairRecGen.add_toRef, Cleap.Bridge.PairSound.Snd.let_, Cleap.Bridge.PairSound.Snd.free, Cleap.Bridge.LetFuelCall.addV_snd, Cleap.Bridge.PairRec.Snd.recNat, Cleap.Bridge.PairSound.Snd.var, Cleap.Bridge.PairSound.Snd.succ, Cleap.Bridge.LetFuelCall.ofNat_le_same]; generated: [Cleap.Bridge.LetFuelCall.call5.R, Cleap.Tests.N.L.instLawfulBProbe, Cleap.Bridge.LetFuelCall.call5.good, Cleap.Bridge.LetFuelCall.call5.typed, Cleap.Bridge.LetFuelCall.call5.bbranching, Cleap.Bridge.LetFuelCall.call5.keyCons, Cleap.Tests.N.L.instLegalProbe, Cleap.Bridge.LetFuelCall.call5.legal]; kind: a theorem about this query; counts: generated 8, reusable 10, by hand for the query 23, registration by hand 1; axioms: propext + Quot.sound
  sound: not registered
  certified and covered (the literal conjunction of the two, not correctness): derived (`Cleap.Bridge.certified_covered`), for every observation, not registered
-/
#guard_msgs in
#logic_record call5

end Cleap.Bridge.S5Call5
