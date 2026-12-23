import Cleap.Meta.Connect
library_module generator

/-!
# Cleap.Std.ProdCore: the product lift's definitions (internal; step P2.1, split in step P6.5)

**Internal.** Import `Cleap.Std.Prod`, the owner's public module, which exports this module and
the owner's instances together (doc/TASK-P6.md J8). A module that imports this one alone sees the
lift without its instances; nothing outside `Cleap/Std/` does so (I4 of doc/TASK-P6.md, pinned in
`Cleap.Bridge.ProdCoreOnly`).

doc/TASK-P2.md O1, O2, L1. `Prod` is defined in Lean's core, so its lift can't sit beside its
definition. Before step P2 every user module that needed pairs derived `Prod.L` itself, and
two such modules could not be imported together (REPORT-P1 F8; pinned in P2.0: "environment
already contains 'Prod.L.ctorElimType'"). This module is the only place where `Prod` is lifted:
`deriving Lifted` for `Prod` anywhere else is refused with a message that names the public module
(`Cleap.Meta.derivingLifted`). The table is generic in the field types, under their `TermTyping`
instances.

**The typing table (step P1.3).** Until step P1.3 it was text elaborated right after the lift
(`ensureProdTable`). It is now ordinary source, the same declarations (L1): a typing predicate
`Prod.L.TY` for pairs of typed fields (the rules of a reference type's `Typed`, with `mk` taking
typed fields and `hole` at the product type code), and narrowing. The `TermTyping` instance built
on it is the owner's (`Cleap.Std.ProdInst`, step P5).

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

/-! ## Scope (step P2.2)

The scope predicate of a pair (G10 with guard condition `Gc`, as each connected type's `T.L.SW`):
`mk` takes scoped fields, a hole is in scope like any ID. With `GuardOK` it is the goodness the
generator proves for a match site on a pair (`Cleap.Meta.goodGroup`), so that a query that
matches on a free pair gets `q.good`, and from it the scope that conservation needs
(`Completes.good_scoped`, O4). Narrowing a hole of a pair decides the pair (constructor `mk`,
arity two), which brings both fields into scope: the rule of O5, a field is in scope only under
a decision on its own parent. -/

section Scope

open KicsLean

variable {α β : Type} [NonDet α] [NonDet β] [ScopeShape α] [ScopeShape β]

/-- A pair scoped in `Γ`, its guards satisfying `Gc`. -/
inductive Prod.L.SW (Gc : Scope → Constraint → Prop) : Scope → Prod.L α β → Prop
  | mk {Γ : Scope} {a : α} {b : β} : ScopeShape.SW Gc Γ a → ScopeShape.SW Gc Γ b →
      Prod.L.SW Gc Γ (Prod.L.mk a b)
  | choice {Γ : Scope} {i : ID} {ars : List Nat} {alts : Nat → Prod.L α β} : InScope Γ i →
      (∀ k a, nth ars k = some a → Prod.L.SW Gc ((i, a) :: Γ) (alts k)) →
      Prod.L.SW Gc Γ (Prod.L.choice i ars alts)
  | fail {Γ : Scope} : Prod.L.SW Gc Γ Prod.L.fail
  | hole {Γ : Scope} {i : ID} : InScope Γ i → Prod.L.SW Gc Γ (Prod.L.hole i)
  | guard {Γ : Scope} {g : ID} {c : Constraint} {x : Prod.L α β} : Gc Γ c → Prod.L.SW Gc Γ x →
      Prod.L.SW Gc Γ (Prod.L.guard g c x)
  | cut {Γ : Scope} : Prod.L.SW Gc Γ Prod.L.cut

theorem Prod.L.SW.weaken {Gc : Scope → Constraint → Prop} (hG : GcMono Gc) {Γ Γ' : Scope}
    {t : Prod.L α β} (hs : Scope.Sub Γ Γ') (h : Prod.L.SW Gc Γ t) : Prod.L.SW Gc Γ' t := by
  induction h generalizing Γ' with
  | mk ha hb => exact .mk (ScopeShape.weaken hG hs ha) (ScopeShape.weaken hG hs hb)
  | choice hi _ ih => exact .choice (InScope.mono hs hi) fun k a h => ih k a h (hs.cons _)
  | fail => exact .fail
  | hole hi => exact .hole (InScope.mono hs hi)
  | guard hc _ ih => exact .guard (hG _ _ _ hs hc) (ih hs)
  | cut => exact .cut

instance Prod.L.instScopeShape : ScopeShape (Prod.L α β) :=
  ⟨Prod.L.SW, Prod.L.SW.weaken, Prod.L.SW.choice, Prod.L.SW.fail, Prod.L.SW.cut,
    Prod.L.SW.guard⟩

instance Prod.L.instHoleSW : Cleap.HoleSW (Prod.L α β) := ⟨fun hi => Prod.L.SW.hole hi⟩

/-- The walker's form of `mk`: a pair of good fields is good. -/
theorem Prod.L.mk_good {Γ : Scope} {a : α} {b : β} (ha : GoodS Γ a) (hb : GoodS Γ b) :
    GoodS Γ (Prod.L.mk a b) := Prod.L.SW.mk ha hb

/-- A hole of a pair in scope is good. -/
theorem Prod.L.hole_good {Γ : Scope} {i : ID} (hi : InScope Γ i) :
    GoodS Γ (NonDet.hole i : Prod.L α β) := Prod.L.SW.hole hi

/-- Narrowing a hole of a pair in scope: the continuation sees the pair of the two field holes,
in the scope extended by the decision on the pair. -/
theorem Prod.L.narrow_good [Cleap.HoleSW α] [Cleap.HoleSW β] {γ : Type} [NonDet γ]
    [ScopeShape γ] {Γ : Scope} {i : ID} (hi : InScope Γ i) {k : Prod.L α β → γ}
    (hk : ∀ a t, GoodS ((i, a) :: Γ) t → GoodS ((i, a) :: Γ) (k t)) :
    GoodS Γ (Prod.L.narrow i k) := by
  unfold Prod.L.narrow
  apply ScopeShape.choice hi
  intro j a h
  match j, h with
  | 0, h =>
    cases h
    have hc : ∀ t, t < 2 → InScope ((i, 2) :: Γ) (ID.child t i) := fun _ ht =>
      ⟨InScope.mono (Scope.Sub.choice Γ _) hi, 2, List.mem_cons_self, ht⟩
    exact hk 2 _ (Prod.L.mk_good (Cleap.HoleSW.hole_sw (hc 0 (by decide)))
      (Cleap.HoleSW.hole_sw (hc 1 (by decide))))

end Scope

/-! ## Order (step P3.1)

doc/TASK-P3.md F2, I1. The approximation order on a pair is the order on its fields, with `cut`
below everything, and pointwise on alternatives (the rules of the reference orders,
`KicsLean.Order`): the field orders come from the field types' own `ApproxOrder` instances, so
the table is generic in them (F1, D42). The generator's monotonicity walk uses `Approx.mk` for a
pair built from its fields and `narrow_mono` for narrowing a hole of a pair
(`Cleap.Meta.Evidence`), and it proves a match on a pair by induction on `Prod.L.Approx`, as it
does on a connected type's native order. -/

section Order

open KicsLean

variable {α β : Type} [ApproxOrder α] [ApproxOrder β]

/-- The approximation order on pairs. -/
inductive Prod.L.Approx : Prod.L α β → Prod.L α β → Prop
  | cut (t : Prod.L α β) : Prod.L.Approx .cut t
  | mk {a a' : α} {b b' : β} :
      ApproxOrder.le a a' → ApproxOrder.le b b' → Prod.L.Approx (.mk a b) (.mk a' b')
  | choice {i : ID} {ars : List Nat} {alts alts' : Nat → Prod.L α β} :
      (∀ k, Prod.L.Approx (alts k) (alts' k)) →
      Prod.L.Approx (.choice i ars alts) (.choice i ars alts')
  | fail : Prod.L.Approx .fail .fail
  | hole (i : ID) : Prod.L.Approx (.hole i) (.hole i)
  | guard {g : ID} {c : Constraint} {x x' : Prod.L α β} :
      Prod.L.Approx x x' → Prod.L.Approx (.guard g c x) (.guard g c x')

instance Prod.L.instApproxOrder : ApproxOrder (Prod.L α β) := ⟨Prod.L.Approx⟩

/-- **I1.** Reflexive, given reflexive field orders. -/
theorem Prod.L.Approx.refl [ApproxRefl α] [ApproxRefl β] : ∀ t : Prod.L α β, Prod.L.Approx t t
  | .mk a b => .mk (ApproxRefl.refl a) (ApproxRefl.refl b)
  | .choice _ _ alts => .choice fun k => Prod.L.Approx.refl (alts k)
  | .fail => .fail
  | .hole i => .hole i
  | .guard _ _ x => .guard (Prod.L.Approx.refl x)
  | .cut => .cut _

instance Prod.L.instApproxRefl [ApproxRefl α] [ApproxRefl β] : ApproxRefl (Prod.L α β) :=
  ⟨Prod.L.Approx.refl⟩

/-- **I1.** Reflexivity in the walker's form (a continuation applied to the same pair on both
sides). -/
theorem Prod.L.le_refl [ApproxRefl α] [ApproxRefl β] (t : Prod.L α β) : ApproxOrder.le t t :=
  Prod.L.Approx.refl t

/-- **I1.** Transitive, given transitive field orders (the runtime has no class for
transitivity: the reference orders prove it per type, `N.L.Approx.trans`). -/
theorem Prod.L.Approx.trans
    (hα : ∀ {a b c : α}, ApproxOrder.le a b → ApproxOrder.le b c → ApproxOrder.le a c)
    (hβ : ∀ {a b c : β}, ApproxOrder.le a b → ApproxOrder.le b c → ApproxOrder.le a c)
    {s t u : Prod.L α β} (h₁ : Prod.L.Approx s t) (h₂ : Prod.L.Approx t u) : Prod.L.Approx s u := by
  induction h₁ generalizing u with
  | cut => exact .cut _
  | mk ha hb => cases h₂ with | mk ha' hb' => exact .mk (hα ha ha') (hβ hb hb')
  | choice _ ih => cases h₂ with | choice h => exact .choice fun k => ih k (h k)
  | fail => exact h₂
  | hole => exact h₂
  | guard _ ih => cases h₂ with | guard h => exact .guard (ih h)

/-- **I1.** `cut` is least. -/
theorem Prod.L.cut_le (t : Prod.L α β) : ApproxOrder.le (Prod.L.cut : Prod.L α β) t := .cut t

/-- **I1.** The pair constructor is monotone in each field. -/
theorem Prod.L.mk_le {a a' : α} {b b' : β} (ha : ApproxOrder.le a a') (hb : ApproxOrder.le b b') :
    ApproxOrder.le (Prod.L.mk a b) (Prod.L.mk a' b') := Prod.L.Approx.mk ha hb

variable [NonDet α] [NonDet β]

instance Prod.L.instMonoTarget : MonoTarget (Prod.L α β) :=
  ⟨Prod.L.Approx.cut, Prod.L.Approx.fail, Prod.L.Approx.choice, Prod.L.Approx.guard⟩

omit [ApproxOrder α] [ApproxOrder β] in
/-- **I1.** Narrowing a hole of a pair is monotone in its continuation, at any result with a
lawful order. -/
theorem Prod.L.narrow_mono {γ : Type} [NonDet γ] [ApproxOrder γ] [MonoTarget γ] {i : ID}
    {k k' : Prod.L α β → γ} (hk : ∀ z, ApproxOrder.le (k z) (k' z)) :
    ApproxOrder.le (Prod.L.narrow i k) (Prod.L.narrow i k') := by
  unfold Prod.L.narrow
  exact MonoTarget.choice_le fun j => by
    split
    · exact hk _
    · exact MonoTarget.fail_le

end Order

/-! ## Bound on alternatives (step P3.2)

doc/TASK-P3.md F3, I2. `AW A t` for a pair: its fields carry the bound of their own types, and
every choice of the pair has at most `A` alternatives (the rules of `N.L.AW`). Narrowing a hole
of a pair has **one** alternative, the pair of two field holes (`narrow_aw_one`); the generator
composes bounds with one common `A = 2`, so the bound of a match on a pair is the largest of the
scrutinee's and the continuation's, never their sum (Q20). -/

section Alts

open KicsLean

variable {α β : Type} [NonDet α] [NonDet β] [AltShape α] [AltShape β]

/-- The bound on alternatives of a pair. -/
inductive Prod.L.AW (A : Nat) : Prod.L α β → Prop
  | mk {a : α} {b : β} : AltShape.AW A a → AltShape.AW A b → Prod.L.AW A (.mk a b)
  | choice {i : ID} {ars : List Nat} {alts : Nat → Prod.L α β} : ars.length ≤ A →
      (∀ k, k < ars.length → Prod.L.AW A (alts k)) → Prod.L.AW A (.choice i ars alts)
  | fail : Prod.L.AW A .fail
  | hole {i : ID} : Prod.L.AW A (.hole i)
  | guard {g : ID} {c : Constraint} {x : Prod.L α β} : Prod.L.AW A x →
      Prod.L.AW A (.guard g c x)
  | cut : Prod.L.AW A .cut

theorem Prod.L.AW.mono {A A' : Nat} (hA : A ≤ A') {t : Prod.L α β} (h : Prod.L.AW A t) :
    Prod.L.AW A' t := by
  induction h with
  | mk ha hb => exact .mk (AltShape.mono hA ha) (AltShape.mono hA hb)
  | choice hl _ ih => exact .choice (Nat.le_trans hl hA) fun k hk => ih k hk
  | fail => exact .fail
  | hole => exact .hole
  | guard _ ih => exact .guard ih
  | cut => exact .cut

instance Prod.L.instAltShape : AltShape (Prod.L α β) :=
  ⟨Prod.L.AW, fun h t => Prod.L.AW.mono h t, fun hl h => .choice hl h, .fail, .cut, .hole,
    fun h => .guard h⟩

/-- **I2.** A pair of bounded fields is bounded. -/
theorem Prod.L.mk_aw {A : Nat} {a : α} {b : β} (ha : AltShape.AW A a) (hb : AltShape.AW A b) :
    AltShape.AW A (Prod.L.mk a b) := Prod.L.AW.mk ha hb

/-- **I2.** A hole of a pair is bounded. -/
theorem Prod.L.hole_aw {A : Nat} {i : ID} : AltShape.AW A (NonDet.hole i : Prod.L α β) :=
  Prod.L.AW.hole

/-- **I2.** Narrowing a hole of a pair: one alternative, so a bound of one suffices for the
choice; the continuation sees the pair of two field holes, which is bounded at any `A`. -/
theorem Prod.L.narrow_aw_one {γ : Type} [NonDet γ] [AltShape γ] {A : Nat} (hA : 1 ≤ A) {i : ID}
    {k : Prod.L α β → γ} (hk : ∀ t, AltShape.AW A t → AltShape.AW A (k t)) :
    AltShape.AW A (Prod.L.narrow i k) := by
  unfold Prod.L.narrow
  refine AltShape.choice hA fun q hq => ?_
  cases q with
  | zero => exact hk _ (Prod.L.AW.mk AltShape.hole AltShape.hole)
  | succ q => exact absurd (Nat.lt_of_succ_lt_succ hq) (Nat.not_lt_zero q)

/-- **I2.** The walker's form of `narrow_aw_one`, with the side condition `2 ≤ A` that every
connected type's `narrow_aw` takes (the generator's common bound). -/
theorem Prod.L.narrow_aw {γ : Type} [NonDet γ] [AltShape γ] {A : Nat} (hA : 2 ≤ A) {i : ID}
    {k : Prod.L α β → γ} (hk : ∀ t, AltShape.AW A t → AltShape.AW A (k t)) :
    AltShape.AW A (Prod.L.narrow i k) :=
  Prod.L.narrow_aw_one (Nat.le_trans (Nat.le_succ 1) hA) hk

end Alts

/-! ## Axiom pins -/

/-- info: 'Prod.L.narrow_typed' does not depend on any axioms -/
#guard_msgs in #print axioms Prod.L.narrow_typed
/-- info: 'Prod.L.hole_TY' does not depend on any axioms -/
#guard_msgs in #print axioms Prod.L.hole_TY
/-- info: 'Prod.L.narrow_good' does not depend on any axioms -/
#guard_msgs in #print axioms Prod.L.narrow_good
/-- info: 'Prod.L.SW.weaken' does not depend on any axioms -/
#guard_msgs in #print axioms Prod.L.SW.weaken
/-- info: 'Prod.L.Approx.refl' does not depend on any axioms -/
#guard_msgs in #print axioms Prod.L.Approx.refl
/-- info: 'Prod.L.Approx.trans' does not depend on any axioms -/
#guard_msgs in #print axioms Prod.L.Approx.trans
/-- info: 'Prod.L.narrow_mono' does not depend on any axioms -/
#guard_msgs in #print axioms Prod.L.narrow_mono
/-- info: 'Prod.L.AW.mono' does not depend on any axioms -/
#guard_msgs in #print axioms Prod.L.AW.mono
/-- info: 'Prod.L.narrow_aw' does not depend on any axioms -/
#guard_msgs in #print axioms Prod.L.narrow_aw
