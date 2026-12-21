import Cleap.Std.ProdInst
import Cleap.Bridge.FaithfulProd
import Cleap.Source.PairObs
library_module bridge

/-!
# Cleap.Bridge.PairResultRun: a pair-result query from run to joint relation (step P5.4, G7)

doc/TASK-P5.md G7; doc/DESIGN.md D41; `Cleap.Source.PairObs` (step P3's I5). Three runtime
programs whose result is a pair of bits, run by the search, and the joint instances of the run's
answers compared with what the source observes of the corresponding expressions:

* `(free, free)`, two free bits (`twoFreeP`): the four pairs (`twoFree_obs`);
* `let x := free; (x, x)`, one free bit used twice (`sharedP`): the diagonal (`sharedFree_obs`);
* one choice used twice (`choiceTwiceP`, the narrowing of `x` in both fields): the diagonal.

The joint instances of a run are the pairs `p` such that some reported answer has `p` as an
instance under **one** coherent, well-typed valuation that satisfies the answer's map
(`RunJoint`). For the typed and good hole programs, each such pair is also an answer of the
well-typed relation of the program (`searchAt_typed_answers`, G5).
-/

namespace Cleap.Bridge.PairResultRun

/-- Closes `a = b₁ ∨ … ∨ a = b₄` by `rfl` on the right disjunct (up to four). -/
local macro "pick_disjunct" : tactic => `(tactic|
  first
  | exact Or.inl rfl | exact Or.inr rfl | exact Or.inr (Or.inl rfl)
  | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl)))

open KicsLean DecisionMap Cleap.Std.ProdJoint Cleap.Std.ProdInst

/-- A pair of bits. -/
abbrev BB := Prod.L KicsLean.Bool.L KicsLean.Bool.L

/-- The joint instances of the answers of round `n` of `P` at a budget. -/
def RunJoint {α β : Type} [Normalize α] [Semantics α β] (Γ : TypingCtx) (P : Program α)
    (n budget : Nat) (p : β) : Prop :=
  ∃ a ∈ (searchAt P n budget).answers, ∃ σ, Coherent σ ∧ WellTypedValuation Γ σ ∧ (σ ⊨ a.map) ∧
    Instance σ a.value p

/-- The two roots. -/
def x : ID := .prog [0]
def y : ID := .prog [1]

/-- Both roots are bits. -/
def Γ2 : TypingCtx := fun q => if q = [0] ∨ q = [1] then some (.data .bool) else none

/-- A ground bit. -/
def gbit (b : Bool) : GTerm := .app (if b then 1 else 0) []

/-- The valuation giving `x` the bit `b₁` and `y` the bit `b₂`. -/
def σof (b₁ b₂ : Bool) : Valuation := Valuation.ofRoots fun q => if q = [0] then gbit b₁ else gbit b₂

theorem σof_ok (b₁ b₂ : Bool) : Coherent (σof b₁ b₂) ∧ WellTypedValuation Γ2 (σof b₁ b₂) := by
  refine ⟨Valuation.ofRoots_coherent _, wellTyped_ofRootsT ?_⟩
  intro q s h
  simp only [Γ2] at h
  split at h
  · cases h
    split <;> cases b₁ <;> cases b₂ <;> rfl
  · cases h

/-- Step P5's test encoding of a bit. Since step B7 (Y10) the theorems below use the registered
encoding `Faithful.enc`; this one and `encP` stay only for the migration tests
`Cleap.Bridge.PairSource.enc_eq` and `encP_eq`, which say the two agree. -/
def enc (b : Bool) : Cleap.Source.Val .bit := if b then .one else .zero

/-- Step P5's test encoding of a pair of bits (migration test only, see `enc`). -/
def encP (p : Bool × Bool) : Cleap.Source.Val (.pair .bit .bit) := .pair (enc p.1) (enc p.2)

/-! ## `(free, free)`: the four pairs -/

/-- Two free bits. -/
def twoFreeP : Program BB := fun _ _ => .mk (.hole x) (.hole y)

theorem twoFreeP_answers : (searchAt twoFreeP 0 10).answers = [⟨.mk (.hole x) (.hole y), []⟩] := by
  rfl

/-- **G7.** Every pair of bits is a joint instance of the run. -/
theorem twoFree_run (p : Bool × Bool) : RunJoint Γ2 twoFreeP 0 10 p := by
  obtain ⟨b₁, b₂⟩ := p
  refine ⟨⟨.mk (.hole x) (.hole y), []⟩, ?_, σof b₁ b₂, (σof_ok b₁ b₂).1, (σof_ok b₁ b₂).2, ?_, ?_⟩
  · rw [twoFreeP_answers]; exact List.mem_singleton_self _
  · intro e he; simp at he
  unfold Instance
  cases b₁ <;> cases b₂ <;> decide +kernel

/-- **G7, against the source.** The run's joint instances, encoded by the registered encoding
`Faithful.enc` (step B7, Y10), are exactly the source's observations of `(free, free)`. -/
theorem twoFree_matches (v : Cleap.Source.Val (.pair .bit .bit)) :
    Cleap.Source.Obs Cleap.Source.PairObs.twoFree v ↔
      ∃ p : Bool × Bool, v = Faithful.enc p ∧ RunJoint Γ2 twoFreeP 0 10 p := by
  rw [Cleap.Source.PairObs.twoFree_obs]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨(false, false), rfl, twoFree_run _⟩
    · exact ⟨(false, true), rfl, twoFree_run _⟩
    · exact ⟨(true, false), rfl, twoFree_run _⟩
    · exact ⟨(true, true), rfl, twoFree_run _⟩
  · rintro ⟨⟨b₁, b₂⟩, rfl, _⟩
    cases b₁ <;> cases b₂ <;> pick_disjunct

/-- **G7 by completeness** (C1 over the split interface, `searchAt_complete_sim`): the round is
exhaustive, so every value of the program under a coherent, well-typed valuation is a joint
instance of the run. This uses the pair's one step and its fields' hole completeness. -/
theorem twoFree_complete (σ : Valuation) (p : Bool × Bool) (hc : Coherent σ)
    (hσ : WellTypedValuation Γ2 σ) (hv : Semantics.sem σ (twoFreeP 0 Supply.root) = .value p) :
    RunJoint Γ2 twoFreeP 0 10 p := by
  obtain ⟨a, ha, hs, hi⟩ := searchAt_complete_sim twoFreeP 0 10
    (Good.mk (KicsLean.Bool.L.Good.hole trivial) (KicsLean.Bool.L.Good.hole trivial))
    (by decide +kernel) σ p hc hv
  exact ⟨a, ha, σ, hc, hσ, hs, hi⟩

/-- **G5 on the run.** Each joint instance is an answer of the well-typed relation. -/
theorem twoFree_sound (p : Bool × Bool) (h : RunJoint Γ2 twoFreeP 0 10 p) : answers Γ2 twoFreeP p := by
  obtain ⟨a, ha, σ, hc, hσ, hs, hv⟩ := h
  exact searchAt_typed_answers twoFreeP 0 10
    (Good.mk (KicsLean.Bool.L.Good.hole trivial) (KicsLean.Bool.L.Good.hole trivial)) a ha σ p hc hσ hs hv

/-! ## `let x := free; (x, x)`: the diagonal -/

/-- One free bit used twice. -/
def sharedP : Program BB := fun _ _ => .mk (.hole x) (.hole x)

theorem sharedP_answers : (searchAt sharedP 0 10).answers = [⟨.mk (.hole x) (.hole x), []⟩] := by
  rfl

/-- **G7.** The run's joint instances are the diagonal. -/
theorem shared_run (p : Bool × Bool) : RunJoint Γ2 sharedP 0 10 p ↔ p.1 = p.2 := by
  obtain ⟨b₁, b₂⟩ := p
  constructor
  · rintro ⟨a, ha, σ, _, _, _, hv⟩
    rw [sharedP_answers, List.mem_singleton] at ha
    subst ha
    obtain ⟨hu, hw⟩ := (joint_instance σ _ _ b₁ b₂).1 hv
    have := hu.symm.trans hw
    cases this
    rfl
  · intro he
    simp only at he
    subst he
    refine ⟨⟨.mk (.hole x) (.hole x), []⟩, ?_, σof b₁ b₁, (σof_ok b₁ b₁).1, (σof_ok b₁ b₁).2, ?_, ?_⟩
    · rw [sharedP_answers]; exact List.mem_singleton_self _
    · intro e he; simp at he
    unfold Instance
    cases b₁ <;> decide +kernel

/-- **G7, against the source.** -/
theorem shared_matches (v : Cleap.Source.Val (.pair .bit .bit)) :
    Cleap.Source.Obs Cleap.Source.PairObs.sharedFree v ↔
      ∃ p : Bool × Bool, v = Faithful.enc p ∧ RunJoint Γ2 sharedP 0 10 p := by
  rw [Cleap.Source.PairObs.sharedFree_obs]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨(false, false), rfl, (shared_run _).2 rfl⟩
    · exact ⟨(true, true), rfl, (shared_run _).2 rfl⟩
  · rintro ⟨⟨b₁, b₂⟩, rfl, h⟩
    have he := (shared_run _).1 h
    simp only at he
    subst he
    cases b₁ <;> pick_disjunct

/-! ## One choice used twice: the diagonal -/

/-- The alternatives of the choice on `x`: the two bits. -/
def bits : Nat → KicsLean.Bool.L
  | 0 => .false
  | _ => .true

/-- The choice on `x` between the two bits. -/
def coin : KicsLean.Bool.L := .choice x [0, 0] bits

/-- One choice used twice: both fields read the same decision on `x`. -/
def choiceTwiceP : Program BB := fun _ _ => .mk coin coin

/-- The decision on `x` that picks the bit `b`. -/
def pickMap (b : Bool) : DecisionMap := [(x, .ctor (if b then 1 else 0) 0)]

/-- The run reports two answers, one per decision on `x` (their maps, computed by the kernel). -/
theorem choiceTwiceP_maps :
    (searchAt choiceTwiceP 0 10).answers.map (·.map) = [pickMap false, pickMap true] := by
  decide +kernel

theorem choiceTwiceP_good : Simulates.Good [] (choiceTwiceP 0 Supply.root) :=
  Good.mk (KicsLean.Bool.L.Good.choice trivial fun k _ _ => by cases k <;> constructor)
    (KicsLean.Bool.L.Good.choice trivial fun k _ _ => by cases k <;> constructor)

/-- The meaning of the program under one valuation reads the decision on `x` once. -/
theorem choiceTwice_sem_diag (σ : Valuation) (b₁ b₂ : Bool)
    (h : Semantics.sem σ (choiceTwiceP 0 Supply.root) = .value (b₁, b₂)) : b₁ = b₂ := by
  obtain ⟨hu, hw⟩ := (joint_instance σ coin coin b₁ b₂).1 h
  have := hu.symm.trans hw
  cases this
  rfl

/-- **G7.** The run's joint instances are the diagonal: each answer decides `x` once, and both
fields read that decision. -/
theorem choiceTwice_run (p : Bool × Bool) : RunJoint Γ2 choiceTwiceP 0 10 p ↔ p.1 = p.2 := by
  obtain ⟨b₁, b₂⟩ := p
  constructor
  · rintro ⟨a, ha, σ, hc, _, hs, hv⟩
    exact choiceTwice_sem_diag σ b₁ b₂
      (searchAt_agree choiceTwiceP 0 10 choiceTwiceP_good a ha σ _ hc hs hv)
  · intro he
    simp only at he
    subst he
    have hm : pickMap b₁ ∈ (searchAt choiceTwiceP 0 10).answers.map (·.map) := by
      rw [choiceTwiceP_maps]; cases b₁ <;> simp
    obtain ⟨a, ha, hmap⟩ := List.mem_map.mp hm
    have hs : σof b₁ b₁ ⊨ a.map := by
      rw [hmap]
      intro e he
      simp only [pickMap, List.mem_singleton] at he
      subst he
      cases b₁ <;> decide +kernel
    have hws := searchAt_wellScoped_sim choiceTwiceP 0 10 choiceTwiceP_good a ha
    have hagree := Simulates.agree (hws.models (σof_ok b₁ b₁).1 hs)
      (Simulates.good_scoped choiceTwiceP_good) (ScopeSat.nil _) (searchAt_probe choiceTwiceP 0 10 a ha)
    refine ⟨a, ha, σof b₁ b₁, (σof_ok _ _).1, (σof_ok _ _).2, hs, ?_⟩
    unfold Instance
    rw [← hagree]
    cases b₁ <;> decide +kernel

end Cleap.Bridge.PairResultRun

/-! ## Axiom pins -/

/-- info: 'Cleap.Bridge.PairResultRun.twoFree_matches' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairResultRun.twoFree_matches
/-- info: 'Cleap.Bridge.PairResultRun.twoFree_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.PairResultRun.twoFree_complete
/-- info: 'Cleap.Bridge.PairResultRun.twoFree_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.PairResultRun.twoFree_sound
/-- info: 'Cleap.Bridge.PairResultRun.shared_matches' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Bridge.PairResultRun.shared_matches
/-- info: 'Cleap.Bridge.PairResultRun.choiceTwice_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Bridge.PairResultRun.choiceTwice_run
