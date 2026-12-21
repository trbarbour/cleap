import Cleap.Std.ProdCore
library_module generator

/-!
# Cleap.Std.ProdJoint: what an instance of a pair is (step P3.4)

doc/TASK-P3.md F5–F8, I6, I7, X6. A pair-valued result has no `Semantics`, `Agrees` or
`Completes` instance yet (F8): this module fixes, on the runtime side, what such an instance must
mean, and proves it on small hand-built products. The source side is `Cleap.Source.PairObs`.

* `sem σ t`: the meaning of a pair term under **one** valuation `σ` (F5): its fields'
  meanings under that same `σ`, paired. A hole of a pair decodes a ground pair. It is a plain
  function, not an instance: the classes stay unbuilt (F8), and nothing here is registered.
* **The joint instance lemma** (I7, `joint_instance`): `(u, v)` is an instance of `mk a b` under
  `σ` exactly when `u` is an instance of `a` and `v` of `b` under the **same** `σ`. An instance
  of each field apart, under two valuations, is not an instance of the pair (F7, I6).
* **Exposure order** (I7, X6): `semSndFirst` evaluates the second field first (as a probe that
  exposes it first would); it gives the same values as `sem`, so the total relation does not
  depend on the order. Only a failure and a cut may differ, which is work, not meaning (F7).
-/

namespace Cleap.Std.ProdJoint

open KicsLean

theorem seq2_value {A B C : Type} {f : A → B → C} {sa : Sem A} {sb : Sem B} {c : C}
    (h : Sem.seq2 f sa sb = .value c) : ∃ a b, sa = .value a ∧ sb = .value b ∧ f a b = c := by
  cases sa with
  | value a =>
    cases sb with
    | value b => exact ⟨a, b, rfl, rfl, by cases h; rfl⟩
    | fail => cases h
    | cut => cases h
  | fail => cases h
  | cut => cases h

section Joint

variable {α β α' β' : Type} [Semantics α α'] [Semantics β β']

/-- Decode a ground pair (constructor 0 with two arguments). -/
def decodePair (α β : Type) {α' β' : Type} [Semantics α α'] [Semantics β β'] (g : GTerm) :
    Option (α' × β') :=
  match g with
  | .app 0 [g₁, g₂] =>
    match Semantics.decode (α := α) g₁, Semantics.decode (α := β) g₂ with
    | some a, some b => some (a, b)
    | _, _ => none
  | _ => none

/-- **F5.** The meaning of a pair under one valuation: both fields under the same `σ`. -/
def sem (σ : Valuation) : Prod.L α β → Sem (α' × β')
  | .mk a b => Sem.seq2 Prod.mk (Semantics.sem σ a) (Semantics.sem σ b)
  | .choice i ars alts => match choose σ i ars with
    | some k => sem σ (alts k)
    | none => .fail
  | .fail => .fail
  | .hole i => .ofOption (decodePair α β (σ i))
  | .guard _ c x => c.gate σ (sem σ x)
  | .cut => .cut

/-- The same meaning, the second field evaluated first (a probe that exposes it first). -/
def semSndFirst (σ : Valuation) : Prod.L α β → Sem (α' × β')
  | .mk a b => Sem.seq2 (fun v u => (u, v)) (Semantics.sem σ b) (Semantics.sem σ a)
  | .choice i ars alts => match choose σ i ars with
    | some k => semSndFirst σ (alts k)
    | none => .fail
  | .fail => .fail
  | .hole i => .ofOption (decodePair α β (σ i))
  | .guard _ c x => c.gate σ (semSndFirst σ x)
  | .cut => .cut

/-- A joint instance: `p` is the meaning of the pair term `t` under `σ`. -/
def JointInstance (σ : Valuation) (t : Prod.L α β) (p : α' × β') : Prop := sem σ t = .value p

/-- **I7, the joint instance lemma.** `(u, v)` is an instance of `mk a b` under `σ` exactly when
`u` is an instance of `a` and `v` one of `b`, under the same `σ`. -/
theorem joint_instance (σ : Valuation) (a : α) (b : β) (u : α') (v : β') :
    JointInstance σ (Prod.L.mk a b) (u, v) ↔ Instance σ a u ∧ Instance σ b v := by
  unfold JointInstance Instance
  constructor
  · intro h
    obtain ⟨a', b', ha, hb, he⟩ := seq2_value h
    cases he
    exact ⟨ha, hb⟩
  · rintro ⟨ha, hb⟩
    simp only [sem, ha, hb, Sem.seq2, Sem.map]

/-- **I7, X6.** The order of exposure does not change the values: the total relation is the
same whichever field goes first. -/
theorem semSndFirst_value (σ : Valuation) (t : Prod.L α β) (p : α' × β') :
    semSndFirst σ t = .value p ↔ sem σ t = .value p := by
  induction t with
  | mk a b =>
    simp only [semSndFirst, sem]
    constructor
    · intro h
      obtain ⟨v, u, hb, ha, he⟩ := seq2_value h
      subst he
      simp only [ha, hb, Sem.seq2, Sem.map]
    · intro h
      obtain ⟨u, v, ha, hb, he⟩ := seq2_value h
      subst he
      simp only [ha, hb, Sem.seq2, Sem.map]
  | choice i ars alts ih =>
    simp only [semSndFirst, sem]
    split
    · exact ih _
    · exact Iff.rfl
  | fail => exact Iff.rfl
  | hole i => exact Iff.rfl
  | guard g c x ih =>
    simp only [semSndFirst, sem]
    cases c with
    | bind bs =>
      simp only [Constraint.gate_bind]
      split
      · exact ih
      · exact Iff.rfl
    | atom at_ => exact Iff.rfl
  | cut => exact Iff.rfl

end Joint

/-! ## I6: fields realisable apart, not together

One bit `x` (the root `[0]`). The first field is `false` under the guard `x = 0`, the second
`true` under `x = 1`. Each field has an instance; the pair has none, in either order. -/

section Apart

/-- The bit both guards read. -/
def xB : ID := .prog [0]

/-- A field guarded by `x = k`. -/
def guardedAt (g : Nat) (k : Nat) (v : KicsLean.Bool.L) : KicsLean.Bool.L :=
  .guard (.prog [g]) (.bind [(xB, .ctor k 0)]) v

/-- The product of I6. -/
def apart : Prod.L KicsLean.Bool.L KicsLean.Bool.L :=
  .mk (guardedAt 1 0 .false) (guardedAt 2 1 .true)

/-- The valuation making `x` the bit `k`. -/
def σx (k : Nat) : Valuation := Valuation.ofRoots fun _ => .app k []

theorem guardedAt_value {σ : Valuation} {g k : Nat} {v : KicsLean.Bool.L} {b : Bool}
    (h : Semantics.sem σ (guardedAt g k v) = .value b) : (σ xB).ctorIs k 0 = true := by
  have h₂ : Constraint.gate σ (.bind [(xB, .ctor k 0)]) (KicsLean.Bool.L.sem σ v) = .value b := h
  have h' := (Constraint.gate_value h₂).1
  simp only [Constraint.holds, satB, List.all_cons, List.all_nil, Decision.holds,
    Bool.and_true] at h'
  exact h'

/-- **I6.** Each field has an instance (under its own valuation). -/
theorem apart_fields :
    (∃ σ, Coherent σ ∧ Instance σ (guardedAt 1 0 .false) Bool.false) ∧
    (∃ σ, Coherent σ ∧ Instance σ (guardedAt 2 1 .true) Bool.true) :=
  ⟨⟨σx 0, Valuation.ofRoots_coherent _, by unfold Instance; decide +kernel⟩,
   ⟨σx 1, Valuation.ofRoots_coherent _, by unfold Instance; decide +kernel⟩⟩

/-- A ground term's constructor index and arity, from `ctorIs`. -/
theorem ctorIs_eq {g : GTerm} {k a : Nat} (h : g.ctorIs k a = true) : g.index = k ∧ g.arity = a := by
  unfold GTerm.ctorIs at h
  cases h₁ : (g.index == k) <;> cases h₂ : (g.arity == a) <;> rw [h₁, h₂] at h <;> try cases h
  exact ⟨of_decide_eq_true h₁, of_decide_eq_true h₂⟩

theorem ctorIs_both {g : GTerm} (h₀ : g.ctorIs 0 0 = true) (h₁ : g.ctorIs 1 0 = true) : False := by
  have e := (ctorIs_eq h₀).1.symm.trans (ctorIs_eq h₁).1
  cases e

/-- **I6.** The pair has no instance under any valuation. -/
theorem apart_no_pair (σ : Valuation) (p : Bool × Bool) : ¬ JointInstance σ apart p := by
  intro h
  obtain ⟨u, v⟩ := p
  obtain ⟨hu, hv⟩ := (joint_instance σ _ _ u v).1 h
  exact ctorIs_both (guardedAt_value hu) (guardedAt_value hv)

/-- **X6.** Nor with the second field exposed first. -/
theorem apart_no_pair_sndFirst (σ : Valuation) (p : Bool × Bool) :
    semSndFirst σ apart ≠ .value p := fun h =>
  apart_no_pair σ p ((semSndFirst_value σ apart p).1 h)

end Apart

/-! ## I7: compatible fields

The first field is `false` under `x = 0`, the second is `x` itself. Their joint instances are
exactly `(false, false)`, under the valuations with `x = 0`, whichever field goes first. -/

section Together

/-- The product of I7. -/
def together : Prod.L KicsLean.Bool.L KicsLean.Bool.L :=
  .mk (guardedAt 1 0 .false) (.hole xB)

/-- A ground term with constructor `k` and no arguments. -/
theorem ctorIs_nullary {g : GTerm} {k : Nat} (h : g.ctorIs k 0 = true) : g = .app k [] := by
  obtain ⟨hi, ha⟩ := ctorIs_eq h
  cases g with
  | app k' args =>
    cases hi
    cases args with
    | nil => rfl
    | cons _ _ => cases ha

/-- **I7.** The joint instances of `together`. -/
theorem together_joint (σ : Valuation) (p : Bool × Bool) :
    JointInstance σ together p ↔ (σ xB).ctorIs 0 0 = true ∧ p = (Bool.false, Bool.false) := by
  obtain ⟨u, v⟩ := p
  unfold together
  rw [joint_instance]
  unfold Instance
  constructor
  · rintro ⟨hu, hv⟩
    have hx := guardedAt_value hu
    have hu₂ : Constraint.gate σ (.bind [(xB, .ctor 0 0)]) (KicsLean.Bool.L.sem σ .false) =
      .value u := hu
    have hu' := (Constraint.gate_value hu₂).2
    have hv' : Sem.ofOption (KicsLean.Bool.L.decode (σ xB)) = Sem.value v := hv
    rw [ctorIs_nullary hx] at hv'
    cases hu'
    cases hv'
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, he⟩
    cases he
    refine ⟨?_, ?_⟩
    · show Constraint.gate σ (.bind [(xB, .ctor 0 0)]) (KicsLean.Bool.L.sem σ .false) = _
      have hh : (Constraint.bind [(xB, Decision.ctor 0 0)]).holds σ = true := by
        show ([(xB, Decision.ctor 0 0)].all fun e => e.2.holds σ e.1) = true
        simp only [List.all_cons, List.all_nil, Bool.and_true]
        exact hx
      rw [Constraint.gate_eq_of_holds hh]
      rfl
    · show Sem.ofOption (KicsLean.Bool.L.decode (σ xB)) = _
      rw [ctorIs_nullary hx]
      rfl

/-- **I7.** The same relation with the second field exposed first. -/
theorem together_sndFirst (σ : Valuation) (p : Bool × Bool) :
    semSndFirst σ together = .value p ↔ (σ xB).ctorIs 0 0 = true ∧ p = (Bool.false, Bool.false) :=
  (semSndFirst_value σ together p).trans (together_joint σ p)

end Together

end Cleap.Std.ProdJoint

/-! ## Axiom pins -/

/-- info: 'Cleap.Std.ProdJoint.joint_instance' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Std.ProdJoint.joint_instance
/-- info: 'Cleap.Std.ProdJoint.semSndFirst_value' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Std.ProdJoint.semSndFirst_value
/-- info: 'Cleap.Std.ProdJoint.apart_no_pair' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Std.ProdJoint.apart_no_pair
/-- info: 'Cleap.Std.ProdJoint.together_joint' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Std.ProdJoint.together_joint
