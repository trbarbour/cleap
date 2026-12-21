import KicsLean.SortedUnify
import KicsLean.BranchTransport
theorem CleapLibraryModule.KicsLean.SortedGeneric.runtime : True := trivial

/-!
# KicsLean.SortedGeneric: typing lemmas for generated programs (step N2d, part 2)

doc/reports/REPORT-N2.md §7–§8; Fable's plan. The generator proves that a query is typed by its
generated typing context (`q.typed`) by walking its lifted body with one lemma per construct, as
it proves goodness (`KicsLean.GoodGeneric`). This module gives the generic lemmas:

* `TypedShape`: the `NonDet` constructors `fail`, `cut`, `choice`, `guard` keep typing. Instances
  for the reference `N.L` and `Bool.L`, and for a generated type by transport
  (`Transport.typedShape`), from `toRef` commuting with those constructors (`RefHomC`).
* `ensure.L_typed`: `b &> x` at any type with a typing shape.
* `choiceOK_branch`, `typeCodeOf_data`: the side conditions at the query's root supply.
-/

namespace KicsLean

/-- The `NonDet` constructors keep typing. -/
class TypedShape (α : Type) (β : outParam Type) [NonDet α] [Normalize α] [Semantics α β]
    [TermTyping α β] : Prop where
  fail_typed : ∀ {Γ : TypingCtx}, TermTyping.Typed Γ (NonDet.fail : α)
  cut_typed : ∀ {Γ : TypingCtx}, TermTyping.Typed Γ (NonDet.cut : α)
  choice_typed : ∀ {Γ : TypingCtx} {i : ID} {ars : List Nat} {alts : Nat → α}, ChoiceOK Γ i ars →
    (∀ k, TermTyping.Typed Γ (alts k)) → TermTyping.Typed Γ (NonDet.choice i ars alts)
  guard_typed : ∀ {Γ : TypingCtx} {g : ID} {c : Constraint} {x : α}, ConstraintOK Γ c →
    TermTyping.Typed Γ x → TermTyping.Typed Γ (NonDet.guard g c x)

instance : TypedShape N.L Nat := ⟨.fail, .cut, .choice, .guard⟩

instance : TypedShape Bool.L Bool := ⟨.fail, .cut, .choice, .guard⟩

/-- `toRef` commutes with the `NonDet` constructors that `TypedShape` names, besides `hole` and
`guard` (`RefHom`). For a generated type each field is `rfl`. -/
structure RefHomC (α ρ : Type) [NonDet α] [NonDet ρ] (I : RefMaps α ρ) : Prop where
  fail : I.toRef NonDet.fail = NonDet.fail
  cut : I.toRef NonDet.cut = NonDet.cut
  choice : ∀ i ars (alts : Nat → α), I.toRef (NonDet.choice i ars alts) =
    NonDet.choice i ars (fun k => I.toRef (alts k))

/-- **`TypedShape` by transport.** -/
theorem Transport.typedShape {α ρ β β' : Type} [NonDet α] [NonDet ρ] [Normalize ρ]
    [Semantics ρ β'] [TermTyping ρ β'] [TypedShape ρ β'] (I : RefIso α ρ) (V : ValIso β β')
    (H : RefHom α ρ I.toRefMaps) (HC : RefHomC α ρ I.toRefMaps) :
    @TypedShape α β _ (Transport.normalize I.toRefMaps) (Transport.semantics I.toRefMaps V.fwd)
      (Transport.termTyping I V H) :=
  @TypedShape.mk α β _ (Transport.normalize I.toRefMaps) (Transport.semantics I.toRefMaps V.fwd)
    (Transport.termTyping I V H)
    (fun {Γ} => show TermTyping.Typed Γ (I.toRef NonDet.fail) by
      rw [HC.fail]; exact TypedShape.fail_typed)
    (fun {Γ} => show TermTyping.Typed Γ (I.toRef NonDet.cut) by
      rw [HC.cut]; exact TypedShape.cut_typed)
    (fun {Γ i ars alts} hok ha => show TermTyping.Typed Γ (I.toRef (NonDet.choice i ars alts)) by
      rw [HC.choice]; exact TypedShape.choice_typed hok ha)
    (fun {Γ g c x} hc hx => show TermTyping.Typed Γ (I.toRef (NonDet.guard g c x)) by
      rw [H.guard]; exact TypedShape.guard_typed hc hx)

section Generic

variable {α β : Type} [NonDet α] [Normalize α] [Semantics α β] [TermTyping α β] [TypedShape α β]

theorem ensure.G_typed {Γ : TypingCtx} {x : α} {k : Bool.L → α} (hx : TermTyping.Typed Γ x)
    (hk : ∀ {b : Bool.L}, Bool.L.Typed Γ b → TermTyping.Typed Γ (k b)) :
    ∀ {b : Bool.L}, Bool.L.Typed Γ b → TermTyping.Typed Γ (ensure.G x k b) := by
  intro b hb
  induction hb with
  | false => exact TypedShape.fail_typed
  | true => exact hx
  | choice hok _ ih => exact TypedShape.choice_typed hok ih
  | fail => exact TypedShape.fail_typed
  | hole hi =>
    refine TypedShape.choice_typed (choiceOK_bool hi) fun q => ?_
    match q with
    | 0 => exact hk .false
    | 1 => exact hk .true
    | _ + 2 => exact TypedShape.fail_typed
  | guard hc _ ih => exact TypedShape.guard_typed hc ih
  | cut => exact TypedShape.cut_typed

/-- **`b &> x` at any type with a typing shape**, at every fuel. -/
theorem ensure.L_typed (n : Nat) {Γ : TypingCtx} {b : Bool.L} {x : α} (hb : TermTyping.Typed Γ b)
    (hx : TermTyping.Typed Γ x) : TermTyping.Typed Γ (ensure.L n b x) := by
  induction n generalizing b with
  | zero => exact ensure.G_typed hx (fun _ => TypedShape.cut_typed) hb
  | succ n ih => exact ensure.G_typed hx (fun hb' => ih hb') hb

end Generic

/-- A data root of `Γ` has its type code. -/
theorem typeCodeOf_data {Γ : TypingCtx} {p : Path} {s : TypeCode} (h : Γ p = some (.data s)) :
    typeCodeOf Γ (.prog p) = some s := by
  show (match Γ p with
    | some (.data s) => some s
    | _ => none) = _
  rw [h]

/-- A binary choice at a branch site of `Γ` is typed. -/
theorem choiceOK_branch {Γ : TypingCtx} {p : Path} (h : Γ p = some .branch) :
    ChoiceOK Γ (.prog p) [0, 0] := by
  have hn : typeCodeOf Γ (.prog p) = none := by
    show (match Γ p with
      | some (.data s) => some s
      | _ => none) = _
    rw [h]
  intro k a hk
  show CtorOK Γ (.prog p) k a
  unfold CtorOK
  rw [hn]
  match k, hk with
  | 0, hk => cases hk; exact ⟨h, rfl⟩
  | 1, hk => cases hk; exact ⟨h, rfl⟩

/-- Narrowing a number hole is a typed choice. -/
theorem choiceOK_nat {Γ : TypingCtx} {i : ID} (hi : typeCodeOf Γ i = some .nat) :
    ChoiceOK Γ i [0, 1] := by
  intro k a h
  match k, h with
  | 0, h => cases h; exact ctorOK_nat hi (.inl ⟨rfl, rfl⟩)
  | 1, h => cases h; exact ctorOK_nat hi (.inr ⟨rfl, rfl⟩)

/-- Narrowing a typed number hole, with a continuation that keeps typing, is typed (stage 2). -/
theorem N.L.narrow_typed {β γ : Type} [NonDet β] [Normalize β] [Semantics β γ] [TermTyping β γ]
    [TypedShape β γ] {Γ : TypingCtx} {i : ID} (hi : typeCodeOf Γ i = some .nat) {k : N.L → β}
    (hk : ∀ t, N.L.Typed Γ t → TermTyping.Typed Γ (k t)) :
    TermTyping.Typed Γ (N.L.narrow i k) := by
  apply TypedShape.choice_typed (choiceOK_nat hi)
  intro j
  match j with
  | 0 => exact hk _ .zero
  | 1 => exact hk _ (.succ (.hole (by show typeCodeOf Γ (.arg 0 i) = _; rw [typeCodeOf_arg, hi]; rfl)))
  | _ + 2 => exact TypedShape.fail_typed

/-- Narrowing a typed Boolean hole, with a continuation that keeps typing, is typed. -/
theorem Bool.L.narrow_typed {β γ : Type} [NonDet β] [Normalize β] [Semantics β γ] [TermTyping β γ]
    [TypedShape β γ] {Γ : TypingCtx} {i : ID} (hi : typeCodeOf Γ i = some .bool) {k : Bool.L → β}
    (hk : ∀ t, Bool.L.Typed Γ t → TermTyping.Typed Γ (k t)) :
    TermTyping.Typed Γ (Bool.L.narrow i k) := by
  apply TypedShape.choice_typed (choiceOK_bool hi)
  intro j
  match j with
  | 0 => exact hk _ .false
  | 1 => exact hk _ .true
  | _ + 2 => exact TypedShape.fail_typed

/-- info: 'KicsLean.N.L.narrow_typed' does not depend on any axioms -/
#guard_msgs in #print axioms N.L.narrow_typed
/-- info: 'KicsLean.Bool.L.narrow_typed' does not depend on any axioms -/
#guard_msgs in #print axioms Bool.L.narrow_typed
/-- info: 'KicsLean.Transport.typedShape' depends on axioms: [propext] -/
#guard_msgs in #print axioms Transport.typedShape
/-- info: 'KicsLean.ensure.L_typed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ensure.L_typed
/-- info: 'KicsLean.choiceOK_branch' does not depend on any axioms -/
#guard_msgs in #print axioms choiceOK_branch

end KicsLean
