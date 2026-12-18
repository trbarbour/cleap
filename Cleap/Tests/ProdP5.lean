import Cleap.Std.ProdInst
import Cleap.Tests.ProdP4

/-!
# Tests of step P5: a pair result on the split interface

doc/TASK-P5.md. The owner's instances (`Cleap.Std.ProdInst`) at number fields, at a pair of
numbers beside a number (nested), and the search on small pair programs.

* **G2.** The scalars have both halves of the split interface.
* **G3, G6.** The pair's instances resolve, nested ones included, with no case split on the
  field type.
* **G4.** The counterexample kept: the untyped obligation fails for a good, typed pair; the typed
  one holds, and excludes the alias map.
* **I1 to I4.** Typing rejects the raw pair under every context; a fresh pair hole's default has
  the pair's shape; a shared hole gives the diagonal; guarded fields that need `x = 0` and `x = 1`
  give no answer.
* **G5, G6.** The search on typed programs of a pair of numbers and of a number beside a pair.
-/

namespace Cleap.Tests.ProdP5

open KicsLean DecisionMap Cleap.Std.ProdJoint Cleap.Std.ProdInst

/-- A pair of numbers. -/
abbrev NP := Prod.L N.L N.L
/-- A number beside a pair of numbers. -/
abbrev NNP := Prod.L N.L (Prod.L N.L N.L)

/-! ## G2: the scalars -/

example : Simulates N.L Nat := inferInstance
example : Simulates KicsLean.Bool.L Bool := inferInstance
example : TypedInstance N.L Nat := inferInstance
example : TypedInstance KicsLean.Bool.L Bool := inferInstance

/-! ## G3, G6: the pair's instances, nested ones included -/

example : Semantics NP (Nat × Nat) := inferInstance
example : Simulates NP (Nat × Nat) := inferInstance
example : TermTyping NP (Nat × Nat) := inferInstance
example : TypedInstance NP (Nat × Nat) := inferInstance
example : Agrees NP (Nat × Nat) := inferInstance
example : Simulates NNP (Nat × (Nat × Nat)) := inferInstance
example : TermTyping NNP (Nat × (Nat × Nat)) := inferInstance
example : TypedInstance NNP (Nat × (Nat × Nat)) := inferInstance
example : Agrees NNP (Nat × (Nat × Nat)) := inferInstance
example : Simulates (Prod.L KicsLean.Bool.L (Prod.L N.L KicsLean.Bool.L)) (Bool × (Nat × Bool)) :=
  inferInstance

/-- The nested type code is the product of the fields' codes. -/
example : TermTyping.typeCode NNP = .prod .nat (.prod .nat .nat) := rfl

/-! ## G4: the counterexample kept -/

/-- The untyped obligation of `Completes.has_instance`, at the goodness of `Simulates`: every
value of a good term under every well-scoped map has an instance. -/
def UntypedObligation (α : Type) {β : Type} [NonDet α] [Normalize α] [Semantics α β]
    [Simulates α β] : Prop :=
  ∀ {D : DecisionMap} {t a : α}, Simulates.Good [] t → D.WellScoped →
    Normalize.probe D t = .value a → ∃ (σ : Valuation) (v : β), Coherent σ ∧ (σ ⊨ D) ∧
      Instance σ a v

/-- `xp`, a number root beside a pair root, is good. -/
theorem xp_good : Simulates.Good [] ProdP4.xp :=
  Good.mk (N.L.Good.hole trivial) (Good.hole (α := N.L) (β := N.L) trivial)

/-- **G4, the untyped obligation fails** for the good, typed pair of a number root and a pair
root: the well-scoped map that aliases the number root to the pair root gives a value with no
instance under any valuation. -/
theorem g4_untyped_fails : ¬ UntypedObligation NNP := by
  intro h
  obtain ⟨σ, ⟨u, w⟩, _, _, hv⟩ := h xp_good ProdP4.e1_alias_ws ProdP4.e1_alias_probe
  obtain ⟨hu, hw⟩ := (joint_instance σ _ _ u w).1 hv
  exact ProdP4.e1_alias_no_joint σ u w ⟨hu, hw⟩

/-- **G4, the typed obligation holds** for every type with typing, the nested pair included; at
the counterexample it excludes the alias map (not compatible with the context typing `x` a
number and `p` a pair), and under the empty map gives `(0, (0, 0))`. -/
theorem g4_typed_holds :
    (∀ {Γ : TypingCtx} {D : DecisionMap} {t a : NNP}, D.WellScoped → Compatible Γ D →
      TermTyping.Typed Γ t → Normalize.probe D t = .value a →
      ∃ v, Instance (smodel Γ D) a v) ∧
    TermTyping.Typed ProdP4.Γ4 ProdP4.xp ∧ ¬ Compatible ProdP4.Γ4 ProdP4.xpAlias ∧
    Instance (smodel ProdP4.Γ4 []) ProdP4.xp (0, (0, 0)) :=
  ⟨TypedInstance.has_instance, .mk (N.L.Typed.hole rfl) (Prod.L.TY.hole rfl),
    ProdP4.e1_alias_incompatible, by unfold Instance; decide +kernel⟩

/-! ## I1: the raw pair is rejected by typing -/

/-- **I1.** A number hole and a pair hole at one root are typed under no context, so under
neither root type. -/
theorem i1_raw (Γ : TypingCtx) : ¬ TermTyping.Typed Γ ProdP4.raw := by
  intro h
  cases h with
  | mk ha hb => exact ProdP4.e1_untyped Γ ⟨ha, hb⟩

example : ¬ TermTyping.Typed ProdP4.Γnum ProdP4.raw ∧ ¬ TermTyping.Typed ProdP4.Γpair ProdP4.raw :=
  ⟨i1_raw _, i1_raw _⟩

/-! ## I2: a fresh pair hole as a field -/

/-- **I2.** Under the joint model the fresh pair hole of `xp` gets `(0, 0)`, the pair's shape;
under the untyped model it fails. -/
theorem i2_shaped :
    Instance (smodel ProdP4.Γ4 []) (Prod.L.hole ProdP4.p : NP) (0, 0) ∧
    Semantics.sem (DecisionMap.model []) (Prod.L.hole ProdP4.p : NP) = .fail :=
  ⟨by unfold Instance; decide +kernel, by decide +kernel⟩

/-! ## I3: one scalar hole in both fields -/

/-- **I3.** Every instance of `(x, x)` is on the diagonal, under every valuation. -/
theorem i3_diagonal (σ : Valuation) (u v : Nat) : Instance σ ProdP4.xx (u, v) → u = v :=
  ProdP4.b5_diagonal σ u v

/-- The program that returns `(x, x)`. -/
def xxP : Program NP := fun _ _ => ProdP4.xx

theorem xxP_answers : (searchAt xxP 0 10).answers = [⟨ProdP4.xx, []⟩] := by rfl

/-- **I3, through the search.** Every well-typed instance of every answer is on the diagonal,
and is an answer of the well-typed relation. -/
theorem i3_search : ∀ a ∈ (searchAt xxP 0 10).answers, ∀ σ u v, Coherent σ →
    WellTypedValuation ProdP4.Γ4 σ → (σ ⊨ a.map) → Instance σ a.value (u, v) →
    u = v ∧ answers ProdP4.Γ4 xxP (u, v) := by
  intro a ha σ u v hc hσ hs hv
  have ha' : a = ⟨ProdP4.xx, []⟩ := by rw [xxP_answers] at ha; simpa using ha
  have hG : Simulates.Good [] (xxP 0 Supply.root) :=
    Good.mk (N.L.Good.hole trivial) (N.L.Good.hole trivial)
  refine ⟨?_, searchAt_typed_answers xxP 0 10 hG a ha σ (u, v) hc hσ hs hv⟩
  subst ha'
  exact i3_diagonal σ u v hv

/-! ## I4: fields guarded by `x = 0` and `x = 1` -/

/-- The program that returns P3's `apart`. -/
def apartP : Program (Prod.L KicsLean.Bool.L KicsLean.Bool.L) := fun _ _ => apart

/-- **I4.** The search reports no answer, so no answer has a joint instance. -/
theorem i4_none : (searchAt apartP 0 100).answers = [] :=
  List.eq_nil_of_length_eq_zero (by decide +kernel)

theorem i4_no_joint : ∀ a ∈ (searchAt apartP 0 100).answers, ∀ σ (q : Bool × Bool),
    ¬ Instance σ a.value q := by
  rw [i4_none]; intro a ha; cases ha

/-! ## G5, G6: the search on typed pair programs -/

/-- The program that returns `xp`, a number root beside a pair root. -/
def xpP : Program NNP := fun _ _ => ProdP4.xp

theorem xpP_answers : (searchAt xpP 0 10).answers = [⟨ProdP4.xp, []⟩] := by rfl

/-- **G6.** A number beside a pair of numbers: every answer has a compatible map and a joint
instance under one valuation that is also a value of the program, through the instances (no
meaning written field by field). -/
theorem g6_xp : ∀ a ∈ (searchAt xpP 0 10).answers, Compatible ProdP4.Γ4 a.map ∧
    ∃ q : Nat × (Nat × Nat), Instance (smodel ProdP4.Γ4 a.map) a.value q ∧
      answers ProdP4.Γ4 xpP q := by
  intro a ha
  obtain ⟨_, hC, q, _, _, _, hq, _, hans⟩ :=
    pair_search_sound (Γ := ProdP4.Γ4) xpP 0 10 xp_good
      (.mk (N.L.Typed.hole rfl) (Prod.L.TY.hole rfl)) a ha
  exact ⟨hC, q, hq, hans⟩

/-- **G6.** The instance is `(0, (0, 0))`. -/
example : Instance (smodel ProdP4.Γ4 []) ProdP4.xp (0, (0, 0)) := g4_typed_holds.2.2.2

/-- The program that decides `x` to `succ`, as in P4's `Dx`, through a guard: `(x, y)` under
`x = succ _`. -/
def xySuccP : Program NP := fun _ _ =>
  .guard (.prog [9]) (.bind [(ProdP4.x, .ctor 1 1)]) ProdP4.xy

theorem xySuccP_answers :
    (searchAt xySuccP 0 10).answers = [⟨ProdP4.xyDx, [(ProdP4.x, .ctor 1 1)]⟩] := by
  rfl

/-- **G5** on a pair of numbers: the answer's map is compatible and its joint instance under the
joint model is `(1, 0)`, a value of the program under the same valuation. -/
theorem g5_xySucc : Compatible ProdP4.Γ4 [(ProdP4.x, .ctor 1 1)] ∧
    Instance (smodel ProdP4.Γ4 [(ProdP4.x, .ctor 1 1)]) ProdP4.xyDx (1, 0) ∧
    Semantics.sem (smodel ProdP4.Γ4 [(ProdP4.x, .ctor 1 1)]) (xySuccP 0 Supply.root) =
      .value (1, 0) :=
  ⟨ProdP4.Dx_ok.2, by unfold Instance; decide +kernel, by decide +kernel⟩

end Cleap.Tests.ProdP5

/-! ## Axiom pins -/

/-- info: 'Cleap.Tests.ProdP5.g4_untyped_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.ProdP5.g4_untyped_fails
/-- info: 'Cleap.Tests.ProdP5.g4_typed_holds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.ProdP5.g4_typed_holds
/-- info: 'Cleap.Tests.ProdP5.i3_search' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.ProdP5.i3_search
/-- info: 'Cleap.Tests.ProdP5.g6_xp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.ProdP5.g6_xp
