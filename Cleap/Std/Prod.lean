import Cleap.Meta.Surface

/-!
# Cleap.Std.Prod: the one owner of the product lift (step P2.1)

doc/TASK-P2.md O1, O2, L1. `Prod` is defined in Lean's core, so its lift can't sit beside its
definition. Before this step every user module that needed pairs derived `Prod.L` itself, and
two such modules could not be imported together (REPORT-P1 F8; pinned in P2.0: "environment
already contains 'Prod.L.ctorElimType'"). This module is the only place where `Prod` is lifted:
`deriving Lifted` for `Prod` anywhere else is refused with a message that names this module
(`Cleap.Meta.derivingLifted`). `Cleap` imports it, so every client sees one `Prod.L` and one
table, and instantiates the evidence for its field types locally: the table is generic in the
field types, under their `TermTyping` instances.

**The typing table (step P1.3).** Until this step it was text elaborated right after the lift
(`ensureProdTable`). It is now ordinary source, the same declarations (L1): a typing predicate
`Prod.L.TY` for pairs of typed fields (the rules of a reference type's `Typed`, with `mk` taking
typed fields and `hole` at the product type code), and narrowing. No `TermTyping` instance: a
pair is typed only as a scrutinee or an argument, never as a result (Q24).

Field types are read from the position alone, which is all products need. Nothing here assumes
that for other types: a sum's field types would depend on the parent's constructor (O7, D28).
-/

deriving instance Lifted for Prod

/-! ## Typing (step P1.3) -/

/-- A pair of typed fields, typed under `Γ`. -/
inductive Prod.L.TY {α β α' β' : Type} [KicsLean.NonDet α] [KicsLean.Normalize α]
    [KicsLean.Semantics α α'] [KicsLean.TermTyping α α'] [KicsLean.NonDet β] [KicsLean.Normalize β]
    [KicsLean.Semantics β β'] [KicsLean.TermTyping β β'] (Γ : KicsLean.TypingCtx) :
    Prod.L α β → Prop where
  | mk {a : α} {b : β} (ha : KicsLean.TermTyping.Typed Γ a) (hb : KicsLean.TermTyping.Typed Γ b) :
      Prod.L.TY Γ (Prod.L.mk a b)
  | choice {i : KicsLean.ID} {ars : List Nat} {alts : Nat → Prod.L α β} (hc : KicsLean.ChoiceOK Γ i ars)
      (h : ∀ k, Prod.L.TY Γ (alts k)) : Prod.L.TY Γ (Prod.L.choice i ars alts)
  | fail : Prod.L.TY Γ Prod.L.fail
  | hole {i : KicsLean.ID} (hi : KicsLean.typeCodeOf Γ i =
      some (KicsLean.TypeCode.prod (KicsLean.TermTyping.typeCode α) (KicsLean.TermTyping.typeCode β))) :
      Prod.L.TY Γ (Prod.L.hole i)
  | guard {g : KicsLean.ID} {c : KicsLean.Constraint} {x : Prod.L α β} (hc : KicsLean.ConstraintOK Γ c)
      (h : Prod.L.TY Γ x) : Prod.L.TY Γ (Prod.L.guard g c x)
  | cut : Prod.L.TY Γ Prod.L.cut

/-- Narrowing a hole of product type code: both branches are typed. -/
theorem Prod.L.narrow_typed {α β α' β' γ δ : Type} [KicsLean.NonDet α] [KicsLean.Normalize α]
    [KicsLean.Semantics α α'] [KicsLean.TermTyping α α'] [KicsLean.NonDet β] [KicsLean.Normalize β]
    [KicsLean.Semantics β β'] [KicsLean.TermTyping β β'] [KicsLean.NonDet γ] [KicsLean.Normalize γ]
    [KicsLean.Semantics γ δ] [KicsLean.TermTyping γ δ] [KicsLean.TypedShape γ δ]
    {Γ : KicsLean.TypingCtx} {i : KicsLean.ID}
    (hi : KicsLean.typeCodeOf Γ i =
      some (KicsLean.TypeCode.prod (KicsLean.TermTyping.typeCode α) (KicsLean.TermTyping.typeCode β)))
    {k : Prod.L α β → γ} (hk : ∀ t, Prod.L.TY Γ t → KicsLean.TermTyping.Typed Γ (k t)) :
    KicsLean.TermTyping.Typed Γ (Prod.L.narrow i k) := by
  unfold Prod.L.narrow
  apply KicsLean.TypedShape.choice_typed
  · intro j a h
    cases j with
    | zero =>
      cases h
      show KicsLean.CtorOK Γ i 0 2
      unfold KicsLean.CtorOK; rw [hi]; exact ⟨_, rfl, rfl⟩
    | succ j => cases h
  · intro j
    match j with
    | 0 =>
      exact hk _ (.mk (KicsLean.TermTyping.hole_typed (by
          show KicsLean.typeCodeOf Γ (.arg 0 i) = _
          rw [KicsLean.typeCodeOf_arg, hi]; rfl))
        (KicsLean.TermTyping.hole_typed (by
          show KicsLean.typeCodeOf Γ (.arg 1 i) = _
          rw [KicsLean.typeCodeOf_arg, hi]; rfl)))
    | _ + 1 => exact KicsLean.TypedShape.fail_typed

/-- A hole of product type code is typed. -/
theorem Prod.L.hole_TY {α β α' β' : Type} [KicsLean.NonDet α] [KicsLean.Normalize α]
    [KicsLean.Semantics α α'] [KicsLean.TermTyping α α'] [KicsLean.NonDet β] [KicsLean.Normalize β]
    [KicsLean.Semantics β β'] [KicsLean.TermTyping β β'] {Γ : KicsLean.TypingCtx} {i : KicsLean.ID}
    (hi : KicsLean.typeCodeOf Γ i =
      some (KicsLean.TypeCode.prod (KicsLean.TermTyping.typeCode α) (KicsLean.TermTyping.typeCode β))) :
    Prod.L.TY Γ (KicsLean.NonDet.hole i : Prod.L α β) := Prod.L.TY.hole hi

/-! ## Axiom pins -/

/-- info: 'Prod.L.narrow_typed' does not depend on any axioms -/
#guard_msgs in #print axioms Prod.L.narrow_typed
/-- info: 'Prod.L.hole_TY' does not depend on any axioms -/
#guard_msgs in #print axioms Prod.L.hole_TY
