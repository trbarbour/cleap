import Cleap.Bridge.PairTypingTests
import KicsLean.IndexedRounds
import KicsLean.StoreBuilt

/-!
# Cleap.Bridge.PairIterates: a free pair root iterates and runs (step P3.3)

doc/TASK-P3.md I3, I4, X1, X2. Until this step `firstFree` and `linkedFree`
(`Cleap.Bridge.PairTypingTests`) were typed, good and conserving, but had neither refinement
evidence nor a bound on alternatives: the product owner had no order and no bound lemmas. With
`Prod.L.Approx` (P3.1) and `Prod.L.AW` (P3.2) the generator proves both:

* **I3.** `firstFree.R`, `linkedFree.R` (`Refining`, generated), `q.alts` and `q.bbranching`;
* **I4.** for `linkedFree`, exactness (`Capability.exact_of`) gives its instances, which are the
  linked relation's: the one answer aliases the first field to the second, and both bits are
  instances; and the run theorem (`run_witnessed_any`) holds with its premises generated
  (`linkedFree.R`, `linkedFree.bbranching`, `linkedFree.good`, `linkedFree.typed`), the derivation
  by evaluation and the valuation by hand, as for `z7` (`Cleap.Tests.RunGenerated`).

`linkedFree` also needed `=:=` on a Boolean-shaped type to be monotone, which no query had
before (`KicsLean.Bool.L.unify_mono`, a finding of this step; REPORT-P3 F1): `bitLinked` pins it
without pairs.
-/

namespace Cleap.Bridge.PairIterates

open KicsLean Cleap.Bridge Cleap.Bridge.PairTypingTests

/-! ## X1, I3: generated evidence -/

/-- info: firstFree: bounded: firstFree.alts -/
#guard_msgs in #logic_alts firstFree
/-- info: linkedFree: bounded: linkedFree.alts -/
#guard_msgs in #logic_alts linkedFree

/-- info: Cleap.Bridge.PairTypingTests.firstFree: iterates proved, good proved, exact proved, source unsupported -/
#guard_msgs in #logic_outcomes firstFree
/-- info: Cleap.Bridge.PairTypingTests.linkedFree: iterates proved, good proved, exact proved, source unsupported -/
#guard_msgs in #logic_outcomes linkedFree

/-- **I3.** The bundles and bounds, generated. -/
example : Refining Bit.L × Refining Bit.L := (firstFree.R, linkedFree.R)
example : (∀ n, AltShape.AW 2 (firstFree.L n Supply.root)) ∧
    (∀ n, AltShape.AW 2 (linkedFree.L n Supply.root)) := ⟨firstFree.alts, linkedFree.alts⟩
example : (∀ n, BBranching firstFree.ctx (firstFree.L n Supply.root) 2) ∧
    (∀ n, BBranching linkedFree.ctx (linkedFree.L n Supply.root) 2) :=
  ⟨firstFree.bbranching, linkedFree.bbranching⟩

-- The pair's match site is proved before its field's: units of two scrutinee types, callees
-- first (`Cleap.Meta.Evidence.evidenceGroup`).
/-- info: Cleap.Bridge.PairTypingTests.linkedFree.M1.L is monotone: Cleap.Bridge.PairTypingTests.linkedFree.M1.L.mono -/
#guard_msgs in #logic_evidence linkedFree.M1.L

/-! ## `=:=` on a Boolean-shaped type, without pairs -/

/-- Two free bits, linked. Before this step it had no refinement evidence: `Bit.L` had no
`unify_mono`. -/
@[logic] def bitLinked : Bit := let a : Bit := free; let b : Bit := free; (a =:= b) &> b

/-- info: Cleap.Bridge.PairIterates.bitLinked: iterates proved, good proved, exact proved, source unsupported -/
#guard_msgs in #logic_outcomes bitLinked

example (s : Supply) {a a' b b' : Bit.L} (ha : ApproxOrder.le a a') (hb : ApproxOrder.le b b') :
    KicsLean.Bool.L.Approx (unify s a b) (unify s a' b') := Bit.L.unify_mono s ha hb

/-! ## I4, X2: exactness for `linkedFree` -/

/-- The search exhausts at four rounds. -/
theorem linkedFree_exhaustive : (linkedFree.R.search 4).flags.exhaustive = true := by
  decide +kernel

/-- The answer map: the pair decided, the first field aliased to the second. -/
def linkedMap : DecisionMap := [(.arg 0 (.prog [0]), .alias (.arg 1 (.prog [0]))), (.prog [0], .ctor 0 2)]

/-- Its one answer: the second field's hole, under `linkedMap` (a test on the value, since
`Bit.L` has no decidable equality). -/
theorem linkedFree_answers : ((linkedFree.R.search 4).answers.map fun a => (a.map,
    match a.value with | .hole i => some i | _ => none)) = [(linkedMap, some (.arg 1 (.prog [0])))] := by
  decide +kernel

theorem linkedFree_answer : ∃ a ∈ (linkedFree.R.search 4).answers,
    a.map = linkedMap ∧ a.value = Bit.L.hole (.arg 1 (.prog [0])) := by
  have h := linkedFree_answers
  cases hl : (linkedFree.R.search 4).answers with
  | nil => rw [hl] at h; cases h
  | cons a rest =>
    rw [hl] at h
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨hm, hv⟩, _⟩ := h
    refine ⟨a, List.mem_cons_self, hm, ?_⟩
    revert hv; cases a.value <;> simp

/-- **X2, I4.** Exactness, derived from the generated `iterates` and `good`. -/
theorem linkedFree_exact : ∃ n₀, ∀ v : Bit,
    ((∃ a ∈ (linkedFree.R.search 4).answers, ∃ σ, Coherent σ ∧ (σ ⊨ a.map) ∧
        Instance σ a.value v) → answersRaw linkedFree.L v) ∧
    ((∃ m σ, n₀ ≤ m ∧ Coherent σ ∧ Semantics.sem σ (linkedFree.L m Supply.root) = .value v) →
      ∃ a ∈ (linkedFree.R.search 4).answers, ∃ σ, Coherent σ ∧ (σ ⊨ a.map) ∧
        Instance σ a.value v) :=
  KicsLean.Capability.exact_of linkedFree.R.refines linkedFree.good (fun t => (Bit.L.good_untyped t).1) 4 defaultBudget
    linkedFree_exhaustive

/-- The valuation that gives the pair root `[0]` the pair `(b, b)`. -/
def σb (b : Nat) : Valuation := Valuation.ofRoots fun p =>
  if p = [0] then .app 0 [.app b [], .app b []] else .app 0 []

/-- **I4.** The instances are those of the linked relation: each bit is an instance of the one
answer, under the valuation that makes both fields that bit, so each bit is an answer. -/
theorem linkedFree_instances (v : Bit) : answersRaw linkedFree.L v := by
  obtain ⟨a, ha, hm, hv⟩ := linkedFree_answer
  obtain ⟨_, hx⟩ := linkedFree_exact
  apply (hx v).1
  refine ⟨a, ha, ?_⟩
  rw [hm, hv]
  cases v
  · exact ⟨σb 0, Valuation.ofRoots_coherent _, (satB_iff _ _).1 (by decide +kernel),
      by unfold Instance; decide +kernel⟩
  · exact ⟨σb 1, Valuation.ofRoots_coherent _, (satB_iff _ _).1 (by decide +kernel),
      by unfold Instance; decide +kernel⟩

/-! ## I4: the run theorem for `linkedFree` -/

def bview (ls : List Branch) : List (DecisionMap × AtomLog) := ls.map fun b => (b.map, b.log)

def pairB : Branch := ⟨[(.prog [0], .ctor 0 2)], []⟩
def leafB : Branch :=
  ⟨[(.arg 0 (.prog [0]), .alias (.arg 1 (.prog [0]))), (.prog [0], .ctor 0 2)], []⟩

theorem root_kids : bview (bchildren linkedFree.ctx Branch.root (BranchProbe.bprobe Branch.root
    (linkedFree.L 1 Supply.root))) = [(pairB.map, pairB.log)] := by
  decide +kernel

theorem pair_kids : bview (bchildren linkedFree.ctx pairB (BranchProbe.bprobe pairB
    (linkedFree.L 1 Supply.root))) = [(leafB.map, leafB.log)] := by
  decide +kernel

theorem leaf_value : (match BranchProbe.bprobe leafB (linkedFree.L 1 Supply.root) with
    | .value (.hole _) => true | _ => false) = true := by
  decide +kernel

theorem σb_wellTyped (b : Nat) (hb : b < 2) : WellTypedValuation linkedFree.ctx (σb b) :=
  wellTyped_ofRootsT fun p s h => by
    simp only [linkedFree.ctx, linkedFree.ctxR] at h
    repeat (first | (split at h) | cases h)
    all_goals first
      | (cases h; done)
      | (rename_i hr; have hp := congrArg List.reverse hr; rw [List.reverse_reverse] at hp; subst hp
         match b, hb with | 0, _ => decide | 1, _ => decide)

theorem σb_holds (b : Nat) (hb : b < 2) : leafB.Holds linkedFree.ctx (σb b) where
  coherent := Valuation.ofRoots_coherent _
  wellTyped := σb_wellTyped b hb
  sat := (satB_iff _ _).1 (by match b, hb with | 0, _ => decide +kernel | 1, _ => decide +kernel)
  atoms := AtomLog.true_nil _

theorem mem_of_bview {ls : List Branch} {b : Branch} {p : DecisionMap × AtomLog}
    (h : p ∈ bview ls) (hp : p = (b.map, b.log)) : b ∈ ls := by
  simp only [bview, List.mem_map] at h
  obtain ⟨b', hb', he⟩ := h
  rw [hp] at he
  cases b; cases b'; simp only [Prod.mk.injEq] at he; rw [he.1, he.2] at hb'; exact hb'

/-- The derivation at fuel 1: decide the pair, alias the fields, reach the value. -/
theorem linkedFree_derivation {σ : Valuation} (hH : leafB.Holds linkedFree.ctx σ) :
    ∃ v, JDerivation linkedFree.ctx (linkedFree.R.run 1 Supply.root) σ 2 leafB v := by
  have hv0 := Branch.valid_root linkedFree.ctx
  have hm₁ : pairB ∈ bchildren linkedFree.ctx Branch.root
      (BranchProbe.bprobe Branch.root (linkedFree.L 1 Supply.root)) :=
    mem_of_bview (by rw [root_kids]; exact List.mem_singleton_self _) rfl
  have hv₁ := bchildren_valid (β := Bit) (linkedFree.good 1) (linkedFree.typed 1) hv0 pairB hm₁
  have hm₂ : leafB ∈ bchildren linkedFree.ctx pairB
      (BranchProbe.bprobe pairB (linkedFree.L 1 Supply.root)) :=
    mem_of_bview (by rw [pair_kids]; exact List.mem_singleton_self _) rfl
  have hv₂ := bchildren_valid (β := Bit) (linkedFree.good 1) (linkedFree.typed 1) hv₁ leafB hm₂
  have h₀ : Branch.root.Holds linkedFree.ctx σ :=
    { coherent := hH.coherent, wellTyped := hH.wellTyped, sat := (fun _ h => nomatch h),
      atoms := AtomLog.true_nil σ }
  have h₁ : pairB.Holds linkedFree.ctx σ :=
    { coherent := hH.coherent, wellTyped := hH.wellTyped,
      sat := fun e he => hH.sat e (by
        simp only [pairB, List.mem_singleton] at he
        subst he
        exact List.mem_cons_of_mem _ (List.mem_singleton_self _)),
      atoms := AtomLog.true_nil σ }
  have := leaf_value
  split at this
  · rename_i i hp
    exact ⟨_, .step hv0 h₀ hm₁ (.step hv₁ h₁ hm₂ (.nil hv₂ hH)), hp⟩
  · cases this

/-- **I4, the run theorem** on `linkedFree`, every premise generated (`linkedFree.R`,
`linkedFree.bbranching`; the derivation's validity from `linkedFree.good` and `linkedFree.typed`):
for each bit, the run witnesses the leaf from some stage on, and the leaf holds under the
valuation that makes both fields that bit. -/
theorem linkedFree_run (b : Nat) (hb : b < 2) : ∃ v J, ∀ j, J ≤ j → ∃ m, ⟨⟨v, leafB⟩, .witnessed m⟩ ∈
    (roundI linkedFree.ctx 5 (refSchedule fun _ => none) linkedFree.R.run j).candidates ∧
      leafB.Holds linkedFree.ctx (σb b) := by
  obtain ⟨v, hD⟩ := linkedFree_derivation (σb_holds b hb)
  exact ⟨v, run_witnessed_any (β := Bit) linkedFree.ctx (fun _ => none) 5 linkedFree.R (n := 1)
    (fun m _ => linkedFree.bbranching m) hD⟩

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Bridge.PairIterates.linkedFree_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms linkedFree_exact
/-- info: 'Cleap.Bridge.PairIterates.linkedFree_instances' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms linkedFree_instances
/-- info: 'Cleap.Bridge.PairIterates.linkedFree_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms linkedFree_run

end Cleap.Bridge.PairIterates
