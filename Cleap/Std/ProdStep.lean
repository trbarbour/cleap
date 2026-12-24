import Cleap.Std.ProdJoint
import KicsLean.Products
import KicsLean.CountDerivations
library_module generator

/-!
# Cleap.Std.ProdStep: one step of simulation for a pair (step P4.1)

doc/TASK-P4.md B2, B3, Q1. `Completes.simulate` is the obligation that a coherent valuation `σ`
satisfying the map, under which the term has a value, leads the search one step: the probe is a
value, or it has a child that `σ` still satisfies. Step P4 proves it for a pair by hand, as a
theorem beside the class: no instance of a runtime class is added for `Prod.L` (Q7, F8).

* **B2, the probe and children equations.** The pair's probe is its fields' probes, left to
  right (`probe_mk`), and the five outcomes of the left field decide it
  (`probe_mk_value`, `probe_mk_fail`, `probe_mk_cut`, `probe_mk_need`, `probe_mk_assume`). The
  children follow (`children_mk`): the right field's when the left is a value, the left's
  otherwise.
* **B3, one step** (`simulate`, `one_step`). Q1's plan, and nothing more: in the constructor case
  the left field is simulated at the current map; if it asks for a child, that child is the
  pair's; if it gives a value, the right field is simulated at the **same** map. No two terminal
  maps are united. After a child the search probes the pair again; the meaning of the pair
  under `σ` does not mention the map, so it is unchanged (`one_step`).

**What B3 needed** (the report's question): of each field type, the per-node lemmas at every
scope (`KicsLean.ScopedComplete`: goodness, `simulate`) and one more, `HoleComplete`: a hole whose
term under `σ` decodes probes to a value under every well-scoped map that `σ` satisfies (W2 at an
arbitrary ID). The hole case of a pair needs it: deciding a pair hole `i` brings the field
holes `arg 0 c` and `arg 1 c` of its canonical ID `c` into play, and neither `Completes.Good`
(scope `[]` only) nor `ScopedComplete.Good` at the caller's scope covers them. No typing
context was needed: `σ` is given, and its success already fixes the shape of every tree the
step reads.
-/

namespace Cleap.Std.ProdStep

open KicsLean DecisionMap

/-! ## B2: probe and children equations -/

section Equations

variable {α β : Type} [NonDet α] [Normalize α] [NonDet β] [Normalize β]

/-- **B2.** The probe of a pair is its fields' probes, left to right. -/
theorem probe_mk (D : DecisionMap) (a : α) (b : β) :
    Prod.L.probe D (Prod.L.mk a b) =
      Probe.seq2 Prod.L.mk (Normalize.probe D a) (Normalize.probe D b) := by
  simp only [Prod.L.probe]
  cases Normalize.probe D a <;> rfl

/-- `Normalize.probe` on a pair is `Prod.L.probe`. -/
theorem normalize_probe (D : DecisionMap) (t : Prod.L α β) :
    Normalize.probe D t = Prod.L.probe D t := rfl

/-- **B2, the left field gives a value**: the right field is probed at the same map. -/
theorem probe_mk_value {D : DecisionMap} {a a' : α} (b : β)
    (h : Normalize.probe D a = .value a') :
    Prod.L.probe D (Prod.L.mk a b) = (Normalize.probe D b).map (Prod.L.mk a') := by
  rw [probe_mk, h]; rfl

/-- **B2, the left field fails**: so does the pair, whatever the right field. -/
theorem probe_mk_fail {D : DecisionMap} {a : α} (b : β) (h : Normalize.probe D a = .fail) :
    Prod.L.probe D (Prod.L.mk a b) = .fail := by
  rw [probe_mk, h]; rfl

/-- **B2, the left field is cut**: so is the pair. -/
theorem probe_mk_cut {D : DecisionMap} {a : α} (b : β) (h : Normalize.probe D a = .cut) :
    Prod.L.probe D (Prod.L.mk a b) = .cut := by
  rw [probe_mk, h]; rfl

/-- **B2, demand**: the left field's undecided choice is the pair's. -/
theorem probe_mk_need {D : DecisionMap} {a : α} (b : β) {i : ID} {ars : List Nat}
    (h : Normalize.probe D a = .need i ars) : Prod.L.probe D (Prod.L.mk a b) = .need i ars := by
  rw [probe_mk, h]; rfl

/-- **B2, assumption**: the left field's missing bindings are the pair's. -/
theorem probe_mk_assume {D : DecisionMap} {a : α} (b : β) {j : ID} {D' : DecisionMap}
    (h : Normalize.probe D a = .assume j D') :
    Prod.L.probe D (Prod.L.mk a b) = .assume j D' := by
  rw [probe_mk, h]; rfl

/-- **B2, children.** The right field's children when the left is a value; the left's otherwise. -/
theorem children_mk (D : DecisionMap) (a : α) (b : β) :
    children D (Prod.L.probe D (Prod.L.mk a b)) =
      match Normalize.probe D a with
      | .value _ => children D (Normalize.probe D b)
      | _ => children D (Normalize.probe D a) := by
  rw [probe_mk]
  cases Normalize.probe D a <;> cases Normalize.probe D b <;> rfl

/-- **B2, children, the left field a value.** -/
theorem children_mk_value {D : DecisionMap} {a a' : α} (b : β)
    (h : Normalize.probe D a = .value a') :
    children D (Prod.L.probe D (Prod.L.mk a b)) = children D (Normalize.probe D b) := by
  rw [children_mk, h]

/-- **B2, children, the left field not a value.** -/
theorem children_mk_left {D : DecisionMap} {a : α} (b : β)
    (h : ∀ a', Normalize.probe D a ≠ .value a') :
    children D (Prod.L.probe D (Prod.L.mk a b)) = children D (Normalize.probe D a) := by
  rw [children_mk]
  split
  · rename_i x hx; exact absurd hx (h x)
  · rfl

end Equations

/-! ## The law of the probe, for counts (step C6.1) -/

section Counting

variable {α β : Type} [NonDet α] [Normalize α] [OpenSteps α] [NonDet β] [Normalize β] [OpenSteps β]

theorem resolve_open (D : DecisionMap) :
    ∀ (f : Nat) (i : ID), (Prod.L.resolve D f i : Probe (Prod.L α β)).Open D
  | 0, _ => trivial
  | f + 1, i => by
    rw [Prod.L.resolve.eq_2]
    split
    · exact Probe.Open.seq2 id (Probe.Open.seq2 (p := .value Prod.L.mk) id trivial
        (OpenSteps.probe_open D _)) (OpenSteps.probe_open D _)
    · trivial
    · trivial

/-- A pair's probe stops only at a choice that is open, and a guard only adds entries for open IDs. -/
theorem probe_open (D : DecisionMap) : ∀ t : Prod.L α β, (Prod.L.probe D t).Open D
  | .mk a b => probe_mk D a b ▸ (OpenSteps.probe_open D a).seq2 _ (OpenSteps.probe_open D b)
  | .fail | .cut => trivial
  | .hole i => resolve_open D _ i
  | .choice i ars alts => by
    simp only [Prod.L.probe]
    split
    · rename_i h; exact h
    · split
      · exact probe_open D _
      · trivial
  | .guard _ c x => by
    simp only [Prod.L.probe]
    split
    · exact probe_open D x
    · trivial
    · rename_i h; exact Grows.of_checkConstraint h
    · trivial

/-- **The product's law for counts** (doc/TASK-C6.md K1): a capability of its own, apart from
`LawfulProbe`, on the product's own probe. -/
instance instOpenSteps : OpenSteps (Prod.L α β) := ⟨probe_open⟩

end Counting

/-! ## B3: one step of simulation -/

section Simulate

variable {α β α' β' : Type} [NonDet α] [Normalize α] [Semantics α α'] [ScopedComplete α α']
  [NonDet β] [Normalize β] [Semantics β β'] [ScopedComplete β β']

/-- W2 at an arbitrary ID: a hole whose term under `σ` decodes probes to a value, under every
well-scoped map that `σ` satisfies. What the hole case of a pair needs of a field type, beyond
`ScopedComplete`. -/
def HoleComplete (α : Type) {α' : Type} [NonDet α] [Normalize α] [Semantics α α'] : Prop :=
  ∀ {D : DecisionMap} {σ : Valuation} {j : ID} {v : α'}, D.WellScoped → Coherent σ → (σ ⊨ D) →
    Defined σ j → Semantics.decode α (σ j) = some v →
    ∃ a, Normalize.probe D (NonDet.hole j : α) = .value a

/-- `N.L` is hole-complete (`N.L.resolve_complete`). -/
theorem holeComplete_N : HoleComplete N.L := by
  intro D σ j v hD hc hs hj hv
  obtain ⟨r₀, hr₀⟩ := hD.acyclic
  obtain ⟨r, hr, hb⟩ := exists_bounded_rank hr₀
  exact N.L.resolve_complete hD hc hs hr hb (D.length + 1) j v hj
    (by have := hb (D.canon j); omega) hv

/-- `Bool.L` is hole-complete. -/
theorem holeComplete_Bool : HoleComplete Bool.L := by
  intro D σ j v hD hc hs hj hv
  have hm := hD.models hc hs
  have hei := (canon_agree hm hj).2
  show ∃ a, Bool.L.resolve D j = .value a
  simp only [Bool.L.resolve]
  rcases hl : D.lookup (D.canon j) with _ | ⟨k, a⟩ | j'
  · exact ⟨_, rfl⟩
  · have hk := holds_ctor (hs _ (lookup_mem hl))
    simp only at hk
    rw [hei] at hk
    match hg : σ j, hv with
    | .app 0 [], _ =>
      rw [hg] at hk; simp at hk; obtain ⟨rfl, rfl⟩ := hk; exact ⟨_, rfl⟩
    | .app 1 [], _ =>
      rw [hg] at hk; simp at hk; obtain ⟨rfl, rfl⟩ := hk; exact ⟨_, rfl⟩
  · exact absurd hl (lookup_canon_ne_alias hD j j')

/-- Good pairs: fields good at the scope (as for the reference `Pair.L.Good`), choices and
guards as for `N.L`, and a pair hole in scope. -/
inductive Good : Scope → Prod.L α β → Prop
  | mk {Γ : Scope} {a : α} {b : β} : ScopedComplete.Good Γ a → ScopedComplete.Good Γ b →
      Good Γ (.mk a b)
  | choice {Γ : Scope} {i : ID} {ars : List Nat} {alts : Nat → Prod.L α β} : InScope Γ i →
      (∀ k a, nth ars k = some a → Good ((i, a) :: Γ) (alts k)) → Good Γ (.choice i ars alts)
  | fail {Γ : Scope} : Good Γ .fail
  | hole {Γ : Scope} {i : ID} : InScope Γ i → Good Γ (.hole i)
  | guard {Γ : Scope} {g : ID} {c : Constraint} {x : Prod.L α β} : GuardOK Γ c → Good Γ x →
      Good Γ (.guard g c x)
  | cut {Γ : Scope} : Good Γ .cut

omit [NonDet α] [Normalize α] [ScopedComplete α α'] [NonDet β] [Normalize β]
  [ScopedComplete β β'] in
/-- A ground pair decoded: constructor 0 with two arguments that decode. -/
theorem decodePair_some {g : GTerm} {p : α' × β'}
    (h : ProdJoint.decodePair α β g = some p) :
    ∃ g₁ g₂, g = .app 0 [g₁, g₂] ∧ Semantics.decode α g₁ = some p.1 ∧
      Semantics.decode β g₂ = some p.2 := by
  unfold ProdJoint.decodePair at h
  split at h
  · rename_i g₁ g₂
    split at h
    · rename_i a b ha hb
      cases h
      exact ⟨g₁, g₂, rfl, ha, hb⟩
    · cases h
  · cases h

variable {σ : Valuation} {D : DecisionMap}

omit [ScopedComplete α α'] [ScopedComplete β β'] in
/-- **B3, the hole case.** A pair hole whose term under `σ` decodes as a pair probes to a value:
undecided, it is a hole; decided, `σ ⊨ D` forces constructor 0 with two fields, and each field
hole is hole-complete. -/
theorem hole_value (hα : HoleComplete α) (hβ : HoleComplete β) (hD : D.WellScoped)
    (hc : Coherent σ) (hs : σ ⊨ D) {i : ID} (hi : Defined σ i) {p : α' × β'}
    (h : ProdJoint.decodePair α β (σ i) = some p) :
    ∃ a, Prod.L.probe D (Prod.L.hole i : Prod.L α β) = .value a := by
  have hm := hD.models hc hs
  have hei := (canon_agree hm hi).2
  obtain ⟨g₁, g₂, hg, h₁, h₂⟩ := decodePair_some h
  have hdef : ∀ t, t < 2 → Defined σ (.arg t i) := fun t ht => ⟨hi, by rw [hg]; simpa using ht⟩
  have harg : ∀ t (ht : t < 2), σ (.arg t i) = [g₁, g₂][t] := fun t ht => by
    have := hc i t (by rw [hg]; simpa using ht)
    rw [← this]; simp [hg]
  show ∃ a, Prod.L.resolve D (D.length + 1) i = .value a
  rw [Prod.L.resolve.eq_2]
  split
  · obtain ⟨a₁, ha₁⟩ := hα hD hc hs (hdef 0 (by decide)) (by rw [harg 0 (by decide)]; exact h₁)
    obtain ⟨b₁, hb₁⟩ := hβ hD hc hs (hdef 1 (by decide)) (by rw [harg 1 (by decide)]; exact h₂)
    refine ⟨Prod.L.mk a₁ b₁, ?_⟩
    simp only [ID.child]
    rw [ha₁, hb₁]; rfl
  · exact ⟨_, rfl⟩
  · rename_i d hne hl
    cases d with
    | alias j => exact absurd hl (lookup_canon_ne_alias hD i j)
    | ctor k a =>
      have hk := holds_ctor (hs _ (lookup_mem hl))
      simp only at hk
      rw [hei, hg] at hk
      simp at hk
      obtain ⟨rfl, rfl⟩ := hk
      exact absurd rfl hne

/-- **B3, one step, at a scope.** Under a well-scoped map `D`, a coherent `σ ⊨ D` that respects
the scope, and a good pair whose meaning under `σ` is a value: the pair's probe is a value, or
it has a well-scoped child that `σ` satisfies. -/
theorem simulate (hα : HoleComplete α) (hβ : HoleComplete β) (hD : D.WellScoped)
    (hc : Coherent σ) (hs : σ ⊨ D) {Γ : Scope} {t : Prod.L α β} (ht : Good Γ t) :
    ∀ p, ScopeIn D Γ → ScopeSat σ Γ → ProdJoint.sem σ t = .value p →
      (∃ a, Prod.L.probe D t = .value a) ∨
      ∃ D', D' ∈ children D (Prod.L.probe D t) ∧ D'.WellScoped ∧ (σ ⊨ D') := by
  have hm := hD.models hc hs
  induction ht with
  | @mk Γ a b ha hb =>
    intro p hΓ hΓσ h
    simp only [ProdJoint.sem] at h
    obtain ⟨u, v, hu, hv, rfl⟩ := Sem.seq2_value h
    rcases ScopedComplete.simulate hD hc hs ha hΓ hΓσ hu with ⟨a₁, ha₁⟩ | ⟨D', hD', h'⟩
    · -- The left field is a value: simulate the right field at the same map.
      rcases ScopedComplete.simulate hD hc hs hb hΓ hΓσ hv with ⟨b₁, hb₁⟩ | ⟨D', hD', h'⟩
      · exact .inl ⟨.mk a₁ b₁, by rw [probe_mk_value b ha₁, hb₁]; rfl⟩
      · exact .inr ⟨D', by rw [children_mk_value b ha₁]; exact hD', h'⟩
    · -- The left field asks for a child: it is the pair's.
      refine .inr ⟨D', ?_, h'⟩
      rw [children_mk]
      split
      · rename_i x hx; rw [hx] at hD'; simp [children] at hD'
      · exact hD'
  | @choice Γ i ars alts hi _ ih =>
    intro p hΓ hΓσ h
    have hdi := hi.defined hΓσ
    have hei := (canon_agree hm hdi).2
    simp only [ProdJoint.sem] at h
    split at h
    · rename_i k hk
      simp only [choose] at hk
      split at hk
      · rename_i hars
        cases hk
        rcases hl : D.lookup (D.canon i) with _ | d
        · right
          refine ⟨(D.canon i, .ctor (σ i).index (σ i).arity) :: D, ?_, ?_, ?_⟩
          · simp only [Prod.L.probe, hl, children]
            simpa using mem_branchMaps ars 0 _ _ hars
          · exact wellScoped_add_ctor hD (Reach.scoped_canon hD rfl (hi.reach hΓ)) hl _ _
          · rw [DecisionMap.sat_cons]
            refine ⟨?_, hs⟩
            simp only [Decision.holds]
            rw [hei]
            simp [GTerm.ctorIs]
        · cases d with
          | alias j => exact absurd hl (lookup_canon_ne_alias hD i j)
          | ctor k' a' =>
            have hk' := holds_ctor (hs _ (lookup_mem hl))
            simp only at hk'
            rw [hei] at hk'
            obtain ⟨hk1, hk2⟩ := hk'
            rw [hk1, hk2] at hars
            have hpick : (Decision.ctor k' a').pick ars = some k' := by
              simp [Decision.pick, hars]
            have hprobe : Prod.L.probe D (.choice i ars alts) = Prod.L.probe D (alts k') := by
              simp [Prod.L.probe, hl, hpick]
            rw [hprobe]
            rw [hk1] at h
            refine ih k' a' hars p (ScopeIn.cons_decided hΓ hl) ?_ h
            intro q b hqb
            rcases List.mem_cons.mp hqb with he | hqb
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact hk2
            · exact hΓσ _ _ hqb
      · cases hk
    · cases h
  | fail => intro _ _ _ h; cases h
  | @hole Γ i hi =>
    intro p hΓ hΓσ h
    simp only [ProdJoint.sem] at h
    have hdp : ProdJoint.decodePair α β (σ i) = some p := by
      cases hd : ProdJoint.decodePair α β (σ i) with
      | none => rw [hd] at h; cases h
      | some p' => rw [hd] at h; cases h; rfl
    exact .inl (hole_value hα hβ hD hc hs (hi.defined hΓσ) hdp)
  | @guard Γ g c x hg _ ih =>
    intro p hΓ hΓσ h
    simp only [ProdJoint.sem] at h
    obtain ⟨hholds, hx⟩ := Constraint.gate_value h
    clear h
    cases c with
    | atom _ => simp [Constraint.holds] at hholds
    | bind bs =>
      simp only [Constraint.holds, satB_iff] at hholds
      rcases checkConstraint_bind hD hc hs (hg.2 bs rfl D hD hΓ) hholds with
        hok | ⟨j, D', hmiss, hws, hsD'⟩
      · have hprobe : Prod.L.probe D (.guard g (.bind bs) x) = Prod.L.probe D x := by
          simp [Prod.L.probe, hok]
        rw [hprobe]; exact ih p hΓ hΓσ hx
      · right
        refine ⟨D', ?_, hws, hsD'⟩
        simp [Prod.L.probe, hmiss, children]
  | cut => intro _ _ _ h; cases h

/-- **B3, one step, at the top of a program** (the shape of `Completes.simulate`). Given a
coherent `σ` that satisfies the map and a successful joint meaning, the pair's probe gives a
value, or a well-scoped child that `σ` satisfies and under which the meaning is unchanged (the
meaning reads `σ`, never the map). -/
theorem one_step (hα : HoleComplete α) (hβ : HoleComplete β) {t : Prod.L α β} (ht : Good [] t)
    (hD : D.WellScoped) (hc : Coherent σ) (hs : σ ⊨ D) {p : α' × β'}
    (h : ProdJoint.sem σ t = .value p) :
    (∃ a, Prod.L.probe D t = .value a) ∨
    ∃ D', D' ∈ children D (Prod.L.probe D t) ∧ D'.WellScoped ∧ (σ ⊨ D') ∧
      ProdJoint.sem σ t = .value p := by
  rcases simulate hα hβ hD hc hs ht p (ScopeIn.nil _) (ScopeSat.nil _) h with h' | ⟨D', h₁, h₂, h₃⟩
  · exact .inl h'
  · exact .inr ⟨D', h₁, h₂, h₃, h⟩

end Simulate

end Cleap.Std.ProdStep

/-! ## Axiom pins -/

/-- info: 'Cleap.Std.ProdStep.probe_mk' does not depend on any axioms -/
#guard_msgs in #print axioms Cleap.Std.ProdStep.probe_mk
/-- info: 'Cleap.Std.ProdStep.children_mk' does not depend on any axioms -/
#guard_msgs in #print axioms Cleap.Std.ProdStep.children_mk
/-- info: 'Cleap.Std.ProdStep.simulate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Std.ProdStep.simulate
/-- info: 'Cleap.Std.ProdStep.one_step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Std.ProdStep.one_step
