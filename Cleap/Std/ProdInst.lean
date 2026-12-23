import Cleap.Std.ProdStep
import Cleap.Std.ProdModel
import KicsLean.SplitComplete
import KicsLean.SortedGeneric
library_module generator

/-!
# Cleap.Std.ProdInst: the product owner's instances on the split interface (step P5.2)

doc/TASK-P5.md W1–W3, W5, G3; doc/DESIGN.md Q24, D41, D42. Step P4 proved a pair's two
obligations beside the classes. This module turns them into instances, **written by hand** in the
owner's package (W5), generic in the field types, so that nested pairs compose (W6):

* `Semantics (Prod.L α β) (α' × β')`: the joint meaning (`ProdJoint.sem`, both fields under one
  valuation) and the pair decoder (`ProdJoint.decodePair`).
* `TermTyping (Prod.L α β) (α' × β')`: the owner's table `Prod.L.TY` and P4's five lemmas
  (`ProdModel.probe_ok`, `probe_value`, `sem_value`, `decodePair_wellTyped`, the field holes'
  type codes). With it the typed existence of an instance holds (W2, `typed_has_instance`, a
  lemma since step P6).
* `Simulates (Prod.L α β) (α' × β')`: the untyped half (W1). `Good` and `Scoped` are P4's rules
  over the fields' `Simulates`; `simulate` is P4's B3, `hole_complete` P4's `hole_value`; agreement
  and well-scoped children are new here. A field hole `arg t i` of a decided pair hole `i` is in
  the scope extended by the decision on `i`, which the fields' `hole_good` covers.
* `Agrees (Prod.L α β) (α' × β')`: S1 at the top of a program, from `Simulates`.

No `Completes` instance: its untyped `has_instance` is false for a good, typed pair (G4,
`Cleap.Tests.ProdP5`). The owner's public module `Cleap.Std.Prod` exports this module with the
lift (step P6.5, J8), so a client that sees the lift sees these instances. Names are in this
namespace, not under
`Prod.L`, so the count of the lift's constants stays the owner's (`Cleap.Bridge.ProdDiamond`).
-/

namespace Cleap.Std.ProdInst

open KicsLean DecisionMap Cleap.Std.ProdJoint

/-! ## Semantics -/

/-- The joint meaning of a pair, and the pair decoder. -/
instance instSemantics {α β α' β' : Type} [Semantics α α'] [Semantics β β'] :
    Semantics (Prod.L α β) (α' × β') :=
  ⟨decodePair α β, ProdJoint.sem⟩

theorem sem_eq {α β α' β' : Type} [Semantics α α'] [Semantics β β'] (σ : Valuation)
    (t : Prod.L α β) : Semantics.sem σ t = ProdJoint.sem σ t := rfl

/-! ## The untyped half -/

section Sim

variable {α β α' β' : Type} [NonDet α] [Normalize α] [Semantics α α'] [Simulates α α']
  [NonDet β] [Normalize β] [Semantics β β'] [Simulates β β']

/-- Good pairs (P4's rules over `Simulates` fields): good fields, choices and guards as for
`N.L`, a pair hole in scope. -/
inductive Good : Scope → Prod.L α β → Prop
  | mk {Γ : Scope} {a : α} {b : β} : Simulates.Good Γ a → Simulates.Good Γ b → Good Γ (.mk a b)
  | choice {Γ : Scope} {i : ID} {ars : List Nat} {alts : Nat → Prod.L α β} : InScope Γ i →
      (∀ k a, nth ars k = some a → Good ((i, a) :: Γ) (alts k)) → Good Γ (.choice i ars alts)
  | fail {Γ : Scope} : Good Γ .fail
  | hole {Γ : Scope} {i : ID} : InScope Γ i → Good Γ (.hole i)
  | guard {Γ : Scope} {g : ID} {c : Constraint} {x : Prod.L α β} : GuardOK Γ c → Good Γ x →
      Good Γ (.guard g c x)
  | cut {Γ : Scope} : Good Γ .cut

/-- Scoped pairs (G10). -/
inductive Scoped : Scope → Prod.L α β → Prop
  | mk {Γ : Scope} {a : α} {b : β} : Simulates.Scoped Γ a → Simulates.Scoped Γ b →
      Scoped Γ (.mk a b)
  | choice {Γ : Scope} {i : ID} {ars : List Nat} {alts : Nat → Prod.L α β} : InScope Γ i →
      (∀ k a, nth ars k = some a → Scoped ((i, a) :: Γ) (alts k)) → Scoped Γ (.choice i ars alts)
  | fail {Γ : Scope} : Scoped Γ .fail
  | hole {Γ : Scope} {i : ID} : InScope Γ i → Scoped Γ (.hole i)
  | guard {Γ : Scope} {g : ID} {c : Constraint} {x : Prod.L α β} : c.Scoped Γ → Scoped Γ x →
      Scoped Γ (.guard g c x)
  | cut {Γ : Scope} : Scoped Γ .cut

theorem Good.scoped {Γ : Scope} {t : Prod.L α β} (h : Good Γ t) : Scoped Γ t := by
  induction h with
  | mk ha hb => exact .mk (Simulates.good_scoped ha) (Simulates.good_scoped hb)
  | choice hi _ ih => exact .choice hi ih
  | fail => exact .fail
  | hole hi => exact .hole hi
  | guard hc _ ih => exact .guard hc.1 ih
  | cut => exact .cut

variable {σ : Valuation} {D : DecisionMap}

/-- The field holes of a pair hole `i` are in scope once `i` is decided with arity two. -/
theorem field_inScope {Γ : Scope} {i : ID} (hi : InScope Γ i) {t : Nat} (ht : t < 2) :
    InScope ((i, 2) :: Γ) (ID.child t i) :=
  ⟨InScope.mono (Scope.Sub.choice Γ _) hi, 2, List.mem_cons_self, ht⟩

/-- A ground pair term's fields, by coherence. -/
theorem pair_args (hc : Coherent σ) {i : ID} {g₁ g₂ : GTerm} (he : σ i = .app 0 [g₁, g₂]) :
    σ (.arg 0 i) = g₁ ∧ σ (.arg 1 i) = g₂ := by
  have h0 := hc i 0 (by rw [he]; simp)
  have h1 := hc i 1 (by rw [he]; simp)
  simp only [he, GTerm.args_app] at h0 h1
  exact ⟨by rw [← h0]; rfl, by rw [← h1]; rfl⟩

omit [NonDet α] [Normalize α] [Simulates α α'] [NonDet β] [Normalize β] [Simulates β β'] in
/-- The joint meaning of a decoded ground pair, field by field. -/
theorem decodePair_app (g₁ g₂ : GTerm) :
    Sem.ofOption (@decodePair α β α' β' _ _ (.app 0 [g₁, g₂])) =
      Sem.seq2 Prod.mk (Sem.ofOption (Semantics.decode α g₁))
        (Sem.ofOption (Semantics.decode β g₂)) := by
  simp only [decodePair]
  cases Semantics.decode α g₁ <;> cases Semantics.decode β g₂ <;> rfl

/-- **S1 for a pair hole.** -/
theorem hole_agree (hm : Models σ D) {Γ : Scope} {i : ID} (hi : InScope Γ i)
    (hΓ : ScopeSat σ Γ) {a : Prod.L α β} (h : Prod.L.probe D (.hole i) = .value a) :
    (ProdJoint.sem σ (Prod.L.hole i : Prod.L α β) : Sem (α' × β')) = ProdJoint.sem σ a := by
  have hdi := hi.defined hΓ
  obtain ⟨_, hei⟩ := canon_agree hm hdi
  change Prod.L.resolve D (D.length + 1) i = _ at h
  rw [Prod.L.resolve.eq_2] at h
  split at h
  · rename_i hl
    obtain ⟨as, he, hlen⟩ := holds_ctor_eq (hm.sat _ (lookup_mem hl))
    rw [hei] at he
    obtain ⟨g₁, g₂, rfl⟩ : ∃ g₁ g₂, as = [g₁, g₂] := by
      match as, hlen with
      | [g₁, g₂], _ => exact ⟨g₁, g₂, rfl⟩
    obtain ⟨f, b₁, hf, h₂, rfl⟩ := Probe.seq2_value h
    obtain ⟨a₁, h₁, rfl⟩ := Probe.map_value hf
    have hΓ' : ScopeSat σ ((i, 2) :: Γ) := by
      intro j b hjb
      rcases List.mem_cons.mp hjb with hx | hjb
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hx; rw [he]; rfl
      · exact hΓ _ _ hjb
    have e₁ := Simulates.agree hm
      (Simulates.good_scoped (Simulates.hole_good (field_inScope (t := 0) hi (by decide)))) hΓ' h₁
    have e₂ := Simulates.agree hm
      (Simulates.good_scoped (Simulates.hole_good (field_inScope (t := 1) hi (by decide)))) hΓ' h₂
    rw [Simulates.sem_hole] at e₁ e₂
    obtain ⟨hg₁, hg₂⟩ := pair_args hm.coherent he
    simp only [ID.child, hg₁, hg₂] at e₁ e₂
    show Sem.ofOption (decodePair α β (σ i)) =
      Sem.seq2 Prod.mk (Semantics.sem σ a₁) (Semantics.sem σ b₁)
    rw [he, decodePair_app, ← e₁, ← e₂]
  · cases h
    show Sem.ofOption (decodePair α β (σ i)) = Sem.ofOption (decodePair α β (σ (D.canon i)))
    rw [hei]
  · cases h

/-- **S1 on pairs, on probes.** -/
theorem agree (hm : Models σ D) {Γ : Scope} {t : Prod.L α β} (ht : Scoped Γ t) :
    ∀ a, ScopeSat σ Γ → Prod.L.probe D t = .value a →
      (ProdJoint.sem σ t : Sem (α' × β')) = ProdJoint.sem σ a := by
  induction ht with
  | @mk Γ a b ha hb =>
    intro r hΓ h
    rw [ProdStep.probe_mk] at h
    obtain ⟨a₁, b₁, h₁, h₂, rfl⟩ := Probe.seq2_value h
    simp only [ProdJoint.sem]
    rw [Simulates.agree hm ha hΓ h₁, Simulates.agree hm hb hΓ h₂]
  | @choice Γ i ars alts hi _ ih =>
    intro a hΓ h
    have hdi := hi.defined hΓ
    simp only [Prod.L.probe] at h
    split at h
    · cases h
    · rename_i d hl
      split at h
      · rename_i k hp
        obtain ⟨hch, a', hars, har⟩ := choose_of_pick hm hdi hl hp
        simp only [ProdJoint.sem, hch]
        refine ih k a' hars a ?_ h
        intro j b hjb
        rcases List.mem_cons.mp hjb with he | hjb
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he; exact har
        · exact hΓ _ _ hjb
      · cases h
  | fail => intro a _ h; cases h
  | hole hi => intro a hΓ h; exact hole_agree hm hi hΓ h
  | guard hc _ ih =>
    intro a hΓ h
    simp only [Prod.L.probe] at h
    split at h
    · rename_i hok
      simp only [ProdJoint.sem, Constraint.gate_eq_of_holds (checkConstraint_ok_holds hm hok hc hΓ)]
      exact ih a hΓ h
    · cases h
    · cases h
    · cases h
  | cut => intro a _ h; cases h

omit [NonDet α] [Normalize α] [Semantics α α'] [Simulates α α'] [NonDet β] [Normalize β]
  [Semantics β β'] [Simulates β β'] in
/-- The children of the probe of a decided pair hole: the right field's when the left is a
value, the left's otherwise. -/
theorem children_fields (p : Probe α) (q : Probe β) :
    children D (Probe.seq2 id (Probe.seq2 id (Probe.value Prod.L.mk) p) q) =
      match p with
      | .value _ => children D q
      | _ => children D p := by
  cases p <;> cases q <;> rfl

/-- **W3 on pairs, one node.** -/
theorem children_ws (hD : D.WellScoped) {Γ : Scope} {t : Prod.L α β} (ht : Good Γ t) :
    ScopeIn D Γ → ∀ D' ∈ children D (Prod.L.probe D t), D'.WellScoped := by
  induction ht with
  | @mk Γ a b ha hb =>
    intro hΓ D' h
    rw [ProdStep.children_mk] at h
    split at h
    · exact Simulates.children_ws hD hb hΓ D' h
    · exact Simulates.children_ws hD ha hΓ D' h
  | @choice Γ i ars alts hi _ ih =>
    intro hΓ D' h
    simp only [Prod.L.probe] at h
    split at h
    · rename_i hl
      exact branchMaps_wellScoped hD (Reach.scoped_canon hD rfl (hi.reach hΓ)) hl ars 0 D' h
    · rename_i d hl
      split at h
      · rename_i k hp
        cases d with
        | alias _ => simp [Decision.pick] at hp
        | ctor k' a' =>
          simp only [Decision.pick] at hp
          split at hp
          · rename_i hars
            cases hp
            exact ih k a' hars (ScopeIn.cons_decided hΓ hl) D' h
          · cases hp
      · simp [children] at h
  | fail => intro _ _ h; simp [Prod.L.probe, children] at h
  | @hole Γ i hi =>
    intro hΓ D' h
    change D' ∈ children D (Prod.L.resolve D (D.length + 1) i) at h
    rw [Prod.L.resolve.eq_2] at h
    split at h
    · rename_i hl
      have hΓ' : ScopeIn D ((i, 2) :: Γ) := ScopeIn.cons_decided hΓ hl
      rw [children_fields] at h
      split at h
      · exact Simulates.children_ws hD
          (Simulates.hole_good (field_inScope (t := 1) hi (by decide))) hΓ' D' h
      · exact Simulates.children_ws hD
          (Simulates.hole_good (field_inScope (t := 0) hi (by decide))) hΓ' D' h
    · simp [children] at h
    · simp [children] at h
  | @guard Γ g c x hg _ ih =>
    intro hΓ D' h
    simp only [Prod.L.probe] at h
    split at h
    · exact ih hΓ D' h
    · simp [children] at h
    · rename_i j D₁ hmiss
      simp only [children, List.mem_singleton] at h
      subst h
      exact checkConstraint_ws hD hg hΓ hmiss
    · simp [children] at h
  | cut => intro _ _ h; simp [Prod.L.probe, children] at h

/-- The fields' hole completeness, in P4's form. -/
theorem holeComplete_of (α : Type) {α' : Type} [NonDet α] [Normalize α] [Semantics α α']
    [Simulates α α'] : ProdStep.HoleComplete α :=
  fun hD hc hs hj hv => Simulates.hole_complete hD hc hs hj hv

/-- **B3 over the split interface.** One step of the search along a valuation (P4's
`ProdStep.simulate`, with fields that have `Simulates`). -/
theorem simulate (hD : D.WellScoped) (hc : Coherent σ) (hs : σ ⊨ D) {Γ : Scope}
    {t : Prod.L α β} (ht : Good Γ t) :
    ∀ p : α' × β', ScopeIn D Γ → ScopeSat σ Γ → ProdJoint.sem σ t = .value p →
      (∃ a, Prod.L.probe D t = .value a) ∨
      ∃ D', D' ∈ children D (Prod.L.probe D t) ∧ D'.WellScoped ∧ (σ ⊨ D') := by
  have hm := hD.models hc hs
  induction ht with
  | @mk Γ a b ha hb =>
    intro p hΓ hΓσ h
    simp only [ProdJoint.sem] at h
    obtain ⟨u, v, hu, hv, rfl⟩ := Sem.seq2_value h
    rcases Simulates.simulate hD hc hs ha hΓ hΓσ hu with ⟨a₁, ha₁⟩ | ⟨D', hD', h'⟩
    · rcases Simulates.simulate hD hc hs hb hΓ hΓσ hv with ⟨b₁, hb₁⟩ | ⟨D', hD', h'⟩
      · exact .inl ⟨.mk a₁ b₁, by rw [ProdStep.probe_mk_value b ha₁, hb₁]; rfl⟩
      · exact .inr ⟨D', by rw [ProdStep.children_mk_value b ha₁]; exact hD', h'⟩
    · refine .inr ⟨D', ?_, h'⟩
      rw [ProdStep.children_mk]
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
    have hdp : decodePair α β (σ i) = some p := by
      cases hd : decodePair α β (σ i) with
      | none => rw [hd] at h; cases h
      | some p' => rw [hd] at h; cases h; rfl
    exact .inl (ProdStep.hole_value (holeComplete_of α) (holeComplete_of β) hD hc hs
      (hi.defined hΓσ) hdp)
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

/-- **G3, the untyped half for pairs.** -/
instance instSimulates : Simulates (Prod.L α β) (α' × β') where
  Good := Good
  Scoped := Scoped
  good_scoped h := Good.scoped h
  hole_good h := .hole h
  sem_hole _ _ := rfl
  agree hm ht hΓ h := agree hm ht _ hΓ h
  children_ws hD ht hΓ := children_ws hD ht hΓ
  simulate hD hc hs ht hΓ hΓσ hv := simulate hD hc hs ht _ hΓ hΓσ hv
  hole_complete hD hc hs hj hv :=
    ProdStep.hole_value (holeComplete_of α) (holeComplete_of β) hD hc hs hj hv

/-- **G3, S1 at the top of a program.** -/
instance instAgrees : Agrees (Prod.L α β) (α' × β') where
  Scoped := Scoped []
  agree hD hc hs ht h := by
    have hp : Prod.L.probe _ _ = .value _ := (eval_value_iff' _ _ _).mp h
    exact agree (hD.models hc hs) ht _ (ScopeSat.nil _) hp

end Sim

/-! ## The typed half -/

section Typed

variable {α β α' β' : Type} [NonDet α] [Normalize α] [Semantics α α'] [TermTyping α α']
  [NonDet β] [Normalize β] [Semantics β β'] [TermTyping β β']

/-- **G3, typing for pairs**: the owner's table and P4's lemmas. -/
instance instTermTyping : TermTyping (Prod.L α β) (α' × β') where
  typeCode := .prod (TermTyping.typeCode α) (TermTyping.typeCode β)
  Typed := Prod.L.TY
  ValTyped := ProdModel.ValTY
  hole_typed h := .hole h
  probe_ok hC ht := ProdModel.probe_ok hC ht
  probe_value hC ht h := ProdModel.probe_value hC ht h
  sem_value hσ h := ProdModel.sem_value hσ h
  decode_wellTyped h := ProdModel.decodePair_wellTyped h

/-- **The constructors keep typing** (step V9, Fable's ruling): the owner's table `Prod.L.TY` has
the four constructors `TypedShape` names, so `b &> x` and a choice over pairs type
(`KicsLean.ensure.L_typed`). The generator emits this instance for every derived lift; the
hand-written product owner lacked it. No premise on the fields. -/
instance instTypedShape : TypedShape (Prod.L α β) (α' × β') :=
  ⟨.fail, .cut, .choice, .guard⟩

/-- **G3, the typed existence of an instance** for pairs (W2): the lemma `wellTyped_instance`
(step P6; step P5's class `TypedInstance`), here stated at the pair. -/
theorem typed_has_instance {Γ : TypingCtx} {D : DecisionMap} {t a : Prod.L α β}
    (hD : D.WellScoped) (hC : Compatible Γ D) (ht : Prod.L.TY Γ t)
    (h : Prod.L.probe D t = .value a) : ∃ p, JointInstance (smodel Γ D) a p :=
  wellTyped_instance (α := Prod.L α β) hD hC ht h

end Typed


/-! ## The search on a typed pair program (step P5.3, G5) -/

section Search

variable {α β α' β' : Type} [NonDet α] [Normalize α] [Semantics α α'] [Simulates α α']
  [TermTyping α α'] [NonDet β] [Normalize β] [Semantics β β'] [Simulates β β'] [TermTyping β β']

/-- **G5.** Every answer of a round of a pair program that is good at the empty scope and typed
in `Γ` (the owner's table) has a compatible, well-scoped map; its value has a joint instance
under the one valuation `smodel Γ a.map`, which is coherent, well-typed and satisfies the map;
and under that same valuation the program's joint meaning is that pair, so the pair is an answer
of the well-typed relation. Fields may be pairs themselves (G6): the instances compose. -/
theorem pair_search_sound {Γ : TypingCtx} (P : Program (Prod.L α β)) (n budget : Nat)
    (hG : Good [] (P n Supply.root)) (ht : Prod.L.TY Γ (P n Supply.root)) :
    ∀ a ∈ (searchAt P n budget).answers, a.map.WellScoped ∧ Compatible Γ a.map ∧
      ∃ p : α' × β', Coherent (smodel Γ a.map) ∧ WellTypedValuation Γ (smodel Γ a.map) ∧
        (smodel Γ a.map ⊨ a.map) ∧ JointInstance (smodel Γ a.map) a.value p ∧
        ProdJoint.sem (smodel Γ a.map) (P n Supply.root) = .value p ∧ answers Γ P p :=
  searchAt_typed_sound (α := Prod.L α β) P n budget hG ht

end Search

end Cleap.Std.ProdInst

/-! ## Axiom pins -/

/-- info: 'Cleap.Std.ProdInst.hole_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Std.ProdInst.hole_agree
/-- info: 'Cleap.Std.ProdInst.agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Std.ProdInst.agree
/-- info: 'Cleap.Std.ProdInst.children_ws' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Std.ProdInst.children_ws
/-- info: 'Cleap.Std.ProdInst.simulate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Std.ProdInst.simulate
/-- info: 'Cleap.Std.ProdInst.typed_has_instance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Std.ProdInst.typed_has_instance
/-- info: 'Cleap.Std.ProdInst.pair_search_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Std.ProdInst.pair_search_sound
