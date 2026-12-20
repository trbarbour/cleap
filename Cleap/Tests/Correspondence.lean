import Cleap.Tests.Constraints
import KicsLean.SemLemmas
open Cleap.Std (N)

/-!
# Cleap.Tests.Correspondence: source correspondence for `add` (TASK-3i I4, J3, T6, T8)

The milestone (I5) needs the generated `add.L` to mean the user's `add` under a coherent
valuation. J3 fixes the statement form: a fuel-bounded valuation lemma, **sound** (a value of
the lifted call comes from values of the arguments) and **complete** (with `need` fuel,
values of the arguments give the value of the call).

The proof goes through the reference (J1, J2 (c)):

1. **T8, translation validation.** `toRef (add.L n x y) = KicsLean.add.L n (toRef x) (toRef y)`:
   the generated program is the hand-written one, up to the connection. One induction per
   unit, using only `toRef_narrow` and the round trip.
2. **Transport of `sem`.** The generated `Semantics` is the reference's mapped through `ofVal`
   (`KicsLean.Transport.sem_eq`, by `rfl`).
3. **Source arithmetic.** `add (ofVal a) (ofVal b) = ofVal (a + b)`.
4. **The reference lemmas** `KicsLean.N.L.add.L_sound` and `add.L_complete` (I0).

Steps 2 and 4 are generic in the function, so `sound_of_toRef` and `complete_of_toRef` take
steps 1 and 3 as hypotheses. They are instantiated twice, as J3 asks:

* `addP`, a plain `def` lifted with `attribute [logic_narrowing]`: the theorem mentions an
  ordinary Lean function.
* `Constraints.add`, a `@[logic] def`: the theorem mentions its skeleton
  `LogicSkel.Cleap.Tests.Constraints.add`, the plain-typed definition the lift was read from.

Generating these lemmas for every definition is Q12 and out of scope.
-/

namespace Cleap.Tests.Correspondence

open Cleap.Tests

/-! ## Generic part: steps 2 and 4 -/

/-- The generated `narrow` commutes with `toRef` (into the reference's `narrow`). -/
theorem toRef_narrow (i : KicsLean.ID) (k : N.L → N.L) :
    (N.L.narrow i k).toRef = KicsLean.N.L.narrow i (fun z => (k (N.L.ofRef z)).toRef) := by
  show KicsLean.N.L.choice i [0, 1] _ = KicsLean.N.L.choice i [0, 1] _
  congr 1; funext j
  rcases j with _ | _ | j <;> rfl

/-- Step 2: the generated semantics is the reference's, decoded by `ofVal`. -/
theorem sem_eq (σ : KicsLean.Valuation) (t : N.L) :
    KicsLean.Semantics.sem σ t = (KicsLean.Semantics.sem σ t.toRef).map N.L.ofVal := rfl

section Generic

variable (F : Nat → N.L → N.L → N.L) (f : N → N → N)
  (hT : ∀ n x y, (F n x y).toRef = KicsLean.add.L n x.toRef y.toRef)
  (hf : ∀ a b, f (N.L.ofVal a) (N.L.ofVal b) = N.L.ofVal (a + b))
include hT hf

/-- J3, sound half, for any `F` that validates against the reference `add.L` (T8) and whose
source `f` is addition on the decoded values. -/
theorem sound_of_toRef {σ : KicsLean.Valuation} (hσ : KicsLean.Coherent σ) {n : Nat}
    {x y : N.L} {v : N} (h : KicsLean.Semantics.sem σ (F n x y) = .value v) :
    ∃ a b, KicsLean.Semantics.sem σ x = .value a ∧ KicsLean.Semantics.sem σ y = .value b ∧
      v = f a b := by
  rw [sem_eq, hT] at h
  obtain ⟨v', hv', rfl⟩ := KicsLean.Transport.Sem.map_eq_value h
  obtain ⟨a, b, ha, hb, rfl⟩ := KicsLean.N.L.add.L_sound hσ hv'
  refine ⟨N.L.ofVal a, N.L.ofVal b, ?_, ?_, (hf a b).symm⟩
  · show (KicsLean.N.L.sem σ x.toRef).map N.L.ofVal = _
    rw [ha]; rfl
  · show (KicsLean.N.L.sem σ y.toRef).map N.L.ofVal = _
    rw [hb]; rfl

/-- J3, complete half: with `need σ x` fuel (T2's A5, read through `toRef`), values of the
arguments give the value of the call. -/
theorem complete_of_toRef {σ : KicsLean.Valuation} (hσ : KicsLean.Coherent σ) {n : Nat}
    {x y : N.L} {a b : N} (hx : KicsLean.Semantics.sem σ x = .value a)
    (hy : KicsLean.Semantics.sem σ y = .value b) (hn : KicsLean.N.L.need σ x.toRef ≤ n) :
    KicsLean.Semantics.sem σ (F n x y) = .value (f a b) := by
  rw [sem_eq] at hx hy
  obtain ⟨a', ha', rfl⟩ := KicsLean.Transport.Sem.map_eq_value hx
  obtain ⟨b', hb', rfl⟩ := KicsLean.Transport.Sem.map_eq_value hy
  have hr := KicsLean.N.L.add.L_complete hσ ha' hb' hn
  show (KicsLean.N.L.sem σ (F n x y).toRef).map N.L.ofVal = _
  rw [hT, hr, hf]; rfl

end Generic

/-! ## Plain source: `def addP` with `attribute [logic_narrowing]` -/

/-- An ordinary Lean definition, lifted without changing it. -/
def addP : N → N → N
  | .zero, y => y
  | .succ x, y => .succ (addP x y)

attribute [logic_narrowing] addP

/-- Step 3 for `addP`. -/
theorem addP_ofVal : ∀ a b, addP (N.L.ofVal a) (N.L.ofVal b) = N.L.ofVal (a + b)
  | 0, b => by rw [Nat.zero_add]; rfl
  | a + 1, b => by
    rw [Nat.succ_add]
    exact congrArg N.succ (addP_ofVal a b)

/-- T8 for the recursion unit of `addP`. -/
theorem toRef_addP_G (n : Nat) (y : N.L) (k : N.L → N.L → N.L)
    (k' : KicsLean.N.L → KicsLean.N.L) (hk : ∀ x, (k y x).toRef = k' x.toRef) :
    ∀ x : N.L, (addP.G k n y x).toRef = KicsLean.add.G y.toRef k' x.toRef := by
  intro x
  induction x with
  | zero => rfl
  | succ x ih => exact congrArg KicsLean.N.L.succ ih
  | choice i ars alts ih => exact congrArg (KicsLean.N.L.choice i ars) (funext ih)
  | fail => rfl
  | hole i =>
    show (N.L.narrow i (k y)).toRef = KicsLean.N.L.narrow i k'
    rw [toRef_narrow]; congr 1; funext z; rw [hk, N.L.toRef_ofRef]
  | guard g c x ih => exact congrArg (KicsLean.N.L.guard g c) ih
  | cut => rfl

/-- T8 for `addP`: the generated lift is the hand-written `KicsLean.add.L`, up to `toRef`. -/
theorem toRef_addP : ∀ (n : Nat) (x y : N.L),
    (addP.L n x y).toRef = KicsLean.add.L n x.toRef y.toRef
  | 0, x, y => toRef_addP_G 0 y _ _ (fun _ => rfl) x
  | n + 1, x, y => toRef_addP_G (n + 1) y _ _ (fun x => toRef_addP n x y) x

/-- T6, sound, plain source. -/
theorem addP.L_sound {σ : KicsLean.Valuation} (hσ : KicsLean.Coherent σ) {n : Nat}
    {x y : N.L} {v : N} (h : KicsLean.Semantics.sem σ (addP.L n x y) = .value v) :
    ∃ a b, KicsLean.Semantics.sem σ x = .value a ∧ KicsLean.Semantics.sem σ y = .value b ∧
      v = addP a b :=
  sound_of_toRef addP.L addP toRef_addP addP_ofVal hσ h

/-- T6, complete, plain source. -/
theorem addP.L_complete {σ : KicsLean.Valuation} (hσ : KicsLean.Coherent σ) {n : Nat}
    {x y : N.L} {a b : N} (hx : KicsLean.Semantics.sem σ x = .value a)
    (hy : KicsLean.Semantics.sem σ y = .value b) (hn : KicsLean.N.L.need σ x.toRef ≤ n) :
    KicsLean.Semantics.sem σ (addP.L n x y) = .value (addP a b) :=
  complete_of_toRef addP.L addP toRef_addP addP_ofVal hσ hx hy hn

/-! ## Logic source: `@[logic] def add` against its skeleton -/

/-- The skeleton of `Constraints.add`: the plain-typed definition the lift was read from. -/
noncomputable abbrev addS : N → N → N := LogicSkel.Cleap.Tests.Constraints.add

/-- Step 3 for the skeleton. -/
theorem addS_ofVal : ∀ a b, addS (N.L.ofVal a) (N.L.ofVal b) = N.L.ofVal (a + b)
  | 0, b => by rw [Nat.zero_add]; rfl
  | a + 1, b => by
    rw [Nat.succ_add]
    exact congrArg N.succ (addS_ofVal a b)

/-- T8 for the recursion unit of `Constraints.add`. -/
theorem toRef_add_G (n : Nat) (y : N.L) (k : N.L → N.L → N.L)
    (k' : KicsLean.N.L → KicsLean.N.L) (hk : ∀ x, (k y x).toRef = k' x.toRef) :
    ∀ x : N.L, (Constraints.add.G k n y x).toRef = KicsLean.add.G y.toRef k' x.toRef := by
  intro x
  induction x with
  | zero => rfl
  | succ x ih => exact congrArg KicsLean.N.L.succ ih
  | choice i ars alts ih => exact congrArg (KicsLean.N.L.choice i ars) (funext ih)
  | fail => rfl
  | hole i =>
    show (N.L.narrow i (k y)).toRef = KicsLean.N.L.narrow i k'
    rw [toRef_narrow]; congr 1; funext z; rw [hk, N.L.toRef_ofRef]
  | guard g c x ih => exact congrArg (KicsLean.N.L.guard g c) ih
  | cut => rfl

/-- T8 for `Constraints.add`. -/
theorem toRef_add : ∀ (n : Nat) (x y : N.L),
    (Constraints.add.L n x y).toRef = KicsLean.add.L n x.toRef y.toRef
  | 0, x, y => toRef_add_G 0 y _ _ (fun _ => rfl) x
  | n + 1, x, y => toRef_add_G (n + 1) y _ _ (fun x => toRef_add n x y) x

/-- T6, sound, logic source. -/
theorem add.L_sound {σ : KicsLean.Valuation} (hσ : KicsLean.Coherent σ) {n : Nat}
    {x y : N.L} {v : N} (h : KicsLean.Semantics.sem σ (Constraints.add.L n x y) = .value v) :
    ∃ a b, KicsLean.Semantics.sem σ x = .value a ∧ KicsLean.Semantics.sem σ y = .value b ∧
      v = addS a b :=
  sound_of_toRef Constraints.add.L addS toRef_add addS_ofVal hσ h

/-- T6, complete, logic source. -/
theorem add.L_complete {σ : KicsLean.Valuation} (hσ : KicsLean.Coherent σ) {n : Nat}
    {x y : N.L} {a b : N} (hx : KicsLean.Semantics.sem σ x = .value a)
    (hy : KicsLean.Semantics.sem σ y = .value b) (hn : KicsLean.N.L.need σ x.toRef ≤ n) :
    KicsLean.Semantics.sem σ (Constraints.add.L n x y) = .value (addS a b) :=
  complete_of_toRef Constraints.add.L addS toRef_add addS_ofVal hσ hx hy hn

/-! ## Cross-checks

The skeleton and the plain source agree, so the two instantiations state the same fact. -/

theorem addS_eq_addP : ∀ a b, addS a b = addP a b
  | .zero, _ => rfl
  | .succ a, b => congrArg N.succ (addS_eq_addP a b)

/-! ## Axioms (pinned)

At most `propext` and `Quot.sound`. Until step A1 the sound halves also needed
`Classical.choice`, through the reference lemma `KicsLean.N.L.add.L_sound` (TASK-A1, A1.3). -/

/-- info: 'Cleap.Tests.Correspondence.toRef_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms toRef_add

/-- info: 'Cleap.Tests.Correspondence.add.L_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms add.L_sound

/-- info: 'Cleap.Tests.Correspondence.add.L_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms add.L_complete

/-- info: 'Cleap.Tests.Correspondence.addP.L_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms addP.L_sound

/-- info: 'Cleap.Tests.Correspondence.addP.L_complete' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms addP.L_complete

end Cleap.Tests.Correspondence
