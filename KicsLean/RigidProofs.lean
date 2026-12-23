import KicsLean.Rigid
import KicsLean.Completeness
theorem CleapLibraryModule.KicsLean.RigidProofs.runtime : True := trivial

/-!
# KicsLean.RigidProofs: theorems A1–A6 of the rigid lift (doc/TASK-T2.md)

The proofs are generic over the `Known` class (as the brief prefers). Each argument type
provides its facts as the fields of `KnownLaws`; each result type provides the facts the
lifts need about the five extra constructors (`MonoTarget`, `SemTarget`, `ScopeShape`) and
about `embed` (`EmbedLaws`). Instances are given for `N.L` and `Bool.L`, as the brief
requires. The theorems for `rigid1`, `rigid2` and `rigidDec` then follow once, from the
fields.

| Id | Theorem | Generic form |
| --- | --- | --- |
| A1 | `rigid1_embed`, `rigid2_embed`, `rigidDec_embed_pos`, `rigidDec_embed_neg` | `KnownLaws.known_embed` |
| A2 | `rigid1_mono`, `rigid2_mono`, `rigidDec_mono` | `KnownLaws.known_mono` |
| A3 | `rigid1_good`, `rigid2_good`, `rigid1_scoped`, `rigid2_scoped` | `KnownLaws.known_sw` |
| A4 | `rigid1_sound`, `rigid2_sound`, `rigidDec_sound` | `KnownLaws.known_sound` |
| A5 | `rigid1_complete`, `rigid2_complete`, `rigidDec_complete` | `KnownLaws.known_complete` |
| A6 | `ignore_subset`, `first_subset`; general form `rigid1_subset` | |

**Scope predicates.** `N.L.Good` and `N.L.Scoped` (and the same for `Bool.L`) differ
only in what they ask of a guard. `SW Gc` ("scoped with") is the common form, with the
guard condition `Gc` as a parameter: `Good = SW GuardOK` and `Scoped = SW Constraint.Scoped`
(`N.L.good_iff`, `N.L.scoped_iff`). One proof per type then covers both (A3).

**The fuel a term needs (A5).** `need σ x` is the fuel `known` needs to make `x` known
under `σ`: along the branches `σ` takes, the largest need of a hole. An `N.L` hole valued
`a` needs `a + 1`, a `Bool.L` hole needs 1, as the brief states.
-/

namespace KicsLean

/-! ## Facts about results: the five extra constructors -/

/-- The approximation order is a congruence for the extra constructors, with `cut` least
(A2). -/
class MonoTarget (R : Type) [NonDet R] [ApproxOrder R] : Prop where
  cut_le : ∀ t : R, ApproxOrder.le NonDet.cut t
  fail_le : ApproxOrder.le (NonDet.fail : R) NonDet.fail
  choice_le : ∀ {i : ID} {ars : List Nat} {alts alts' : Nat → R},
    (∀ k, ApproxOrder.le (alts k) (alts' k)) →
    ApproxOrder.le (NonDet.choice i ars alts) (NonDet.choice i ars alts')
  guard_le : ∀ {g : ID} {c : Constraint} {x x' : R}, ApproxOrder.le x x' →
    ApproxOrder.le (NonDet.guard g c x) (NonDet.guard g c x')

/-- `sem` on the extra constructors, as `Meaning.lean` defines it per type (A4, A5). -/
class SemTarget (R : Type) (β : outParam Type) [NonDet R] [Semantics R β] : Prop where
  sem_choice : ∀ (σ : Valuation) (i : ID) (ars : List Nat) (alts : Nat → R),
    Semantics.sem σ (NonDet.choice i ars alts) =
      match choose σ i ars with
      | some k => Semantics.sem σ (alts k)
      | none => .fail
  sem_fail : ∀ σ : Valuation, Semantics.sem σ (NonDet.fail : R) = .fail
  sem_cut : ∀ σ : Valuation, Semantics.sem σ (NonDet.cut : R) = .cut
  sem_guard : ∀ (σ : Valuation) (g : ID) (c : Constraint) (x : R),
    Semantics.sem σ (NonDet.guard g c x) = c.gate σ (Semantics.sem σ x)

instance : MonoTarget N.L := ⟨.cut, .fail, .choice, .guard⟩
instance : MonoTarget Bool.L := ⟨.cut, .fail, .choice, .guard⟩
instance : SemTarget N.L Nat :=
  ⟨fun σ i ars alts => N.L.sem.eq_3 σ i ars alts, fun _ => rfl, fun _ => rfl,
    fun _ _ _ _ => rfl⟩
instance : SemTarget Bool.L Bool :=
  ⟨fun σ i ars alts => Bool.L.sem.eq_3 σ i ars alts, fun _ => rfl, fun _ => rfl,
    fun _ _ _ _ => rfl⟩

section SemFacts

variable {R β : Type} [NonDet R] [Semantics R β] [SemTarget R β]

theorem sem_fail_ne {σ : Valuation} {v : β} : Semantics.sem σ (NonDet.fail : R) ≠ .value v := by
  rw [SemTarget.sem_fail]; nofun

theorem sem_cut_ne {σ : Valuation} {v : β} : Semantics.sem σ (NonDet.cut : R) ≠ .value v := by
  rw [SemTarget.sem_cut]; nofun

/-- A value of a choice comes from the branch `σ` chooses. -/
theorem sem_choice_value {σ : Valuation} {i : ID} {ars : List Nat} {alts : Nat → R} {v : β}
    (h : Semantics.sem σ (NonDet.choice i ars alts) = .value v) :
    ∃ k, choose σ i ars = some k ∧ Semantics.sem σ (alts k) = .value v := by
  rw [SemTarget.sem_choice] at h
  split at h
  · exact ⟨_, ‹_›, h⟩
  · cases h

/-- A value of a guard: the constraint holds. -/
theorem sem_guard_value {σ : Valuation} {g : ID} {c : Constraint} {x : R} {v : β}
    (h : Semantics.sem σ (NonDet.guard g c x) = .value v) :
    c.holds σ = true ∧ Semantics.sem σ x = .value v := by
  rw [SemTarget.sem_guard] at h
  exact Constraint.gate_value h

end SemFacts

theorem choose_some {σ : Valuation} {i : ID} {ars : List Nat} {k : Nat}
    (h : choose σ i ars = some k) : (σ i).index = k ∧ nth ars k = some (σ i).arity := by
  unfold choose at h
  split at h
  · cases h; exact ⟨rfl, ‹_›⟩
  · cases h

theorem choose_of {σ : Valuation} {i : ID} {ars : List Nat} {k : Nat}
    (hk : (σ i).index = k) (ha : nth ars k = some (σ i).arity) : choose σ i ars = some k := by
  unfold choose; subst hk; simp [ha]

/-! ## Scope predicates -/

/-- `Γ` is contained in `Γ'`. -/
def Scope.Sub (Γ Γ' : Scope) : Prop := ∀ e, e ∈ Γ → e ∈ Γ'

theorem Scope.Sub.refl (Γ : Scope) : Scope.Sub Γ Γ := fun _ h => h

theorem Scope.Sub.trans {Γ Γ' Γ'' : Scope} (h₁ : Scope.Sub Γ Γ') (h₂ : Scope.Sub Γ' Γ'') :
    Scope.Sub Γ Γ'' := fun e h => h₂ e (h₁ e h)

theorem Scope.Sub.cons {Γ Γ' : Scope} (e : ID × Nat) (h : Scope.Sub Γ Γ') :
    Scope.Sub (e :: Γ) (e :: Γ') := by
  intro x hx
  cases hx with
  | head => exact List.mem_cons_self
  | tail _ hx => exact List.mem_cons_of_mem _ (h x hx)

theorem Scope.Sub.tail {Γ Γ' : Scope} (e : ID × Nat) (h : Scope.Sub (e :: Γ) Γ') :
    Scope.Sub Γ Γ' := fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem InScope.mono {Γ Γ' : Scope} (hs : Scope.Sub Γ Γ') : ∀ {i : ID}, InScope Γ i → InScope Γ' i
  | .prog _, _ => trivial
  | .arg _ _, ⟨hp, a, hm, ht⟩ => ⟨InScope.mono hs hp, a, hs _ hm, ht⟩

theorem Scope.Sub.extend {Γ Γ' : Scope} (h : Scope.Sub Γ Γ') (e : ID × Decision) :
    Scope.Sub (Γ.extend e) (Γ'.extend e) := by
  match e with
  | (i, .ctor _ a) => exact Scope.Sub.cons (i, a) h
  | (_, .alias _) => exact h

theorem BindsScoped.mono : ∀ {Γ Γ' : Scope} {bs : Binds}, Scope.Sub Γ Γ' →
    BindsScoped Γ bs → BindsScoped Γ' bs
  | _, _, [], _, _ => trivial
  | _, _, (_, _) :: _, hs, ⟨hi, ha, hr⟩ =>
    ⟨InScope.mono hs hi, fun j hj => InScope.mono hs (ha j hj),
      BindsScoped.mono (hs.extend _) hr⟩

/-- A guard condition that stays true when the scope grows. -/
def GcMono (Gc : Scope → Constraint → Prop) : Prop :=
  ∀ (Γ Γ' : Scope) (c : Constraint), Scope.Sub Γ Γ' → Gc Γ c → Gc Γ' c

theorem Constraint.scoped_mono : GcMono Constraint.Scoped := by
  intro Γ Γ' c hs h
  match c with
  | .bind _ => exact BindsScoped.mono hs h
  | .atom _ => trivial

theorem ScopeIn.anti {D : DecisionMap} {Γ Γ' : Scope} (hs : Scope.Sub Γ Γ')
    (h : ScopeIn D Γ') : ScopeIn D Γ := fun p a hm => h p a (hs _ hm)

theorem GuardOK.mono : GcMono GuardOK := fun _ _ _ hs h =>
  ⟨Constraint.scoped_mono _ _ _ hs h.1, fun bs hc D hD hΓ => h.2 bs hc D hD (ScopeIn.anti hs hΓ)⟩

/-- Lifted types whose terms can be scoped (G10), with the guard condition as a parameter
(A3). The fields say that the predicate is closed under the extra constructors and grows
with the scope. -/
class ScopeShape (L : Type) [NonDet L] where
  /-- `SW Gc Γ t`: every hole and choice ID of `t` is in scope, and every guard satisfies
  `Gc` in its scope. -/
  SW : (Scope → Constraint → Prop) → Scope → L → Prop
  weaken : ∀ {Gc : Scope → Constraint → Prop}, GcMono Gc → ∀ {Γ Γ' : Scope} {t : L},
    Scope.Sub Γ Γ' → SW Gc Γ t → SW Gc Γ' t
  choice : ∀ {Gc : Scope → Constraint → Prop} {Γ : Scope} {i : ID} {ars : List Nat}
    {alts : Nat → L}, InScope Γ i →
    (∀ k a, nth ars k = some a → SW Gc ((i, a) :: Γ) (alts k)) →
    SW Gc Γ (NonDet.choice i ars alts)
  fail : ∀ {Gc : Scope → Constraint → Prop} {Γ : Scope}, SW Gc Γ (NonDet.fail : L)
  cut : ∀ {Gc : Scope → Constraint → Prop} {Γ : Scope}, SW Gc Γ (NonDet.cut : L)
  guard : ∀ {Gc : Scope → Constraint → Prop} {Γ : Scope} {g : ID} {c : Constraint} {x : L},
    Gc Γ c → SW Gc Γ x → SW Gc Γ (NonDet.guard g c x)

/-! ### `N.L` -/

/-- `N.L` terms scoped with guard condition `Gc`. -/
inductive N.L.SW (Gc : Scope → Constraint → Prop) : Scope → N.L → Prop
  | zero {Γ : Scope} : N.L.SW Gc Γ .zero
  | succ {Γ : Scope} {x : N.L} : N.L.SW Gc Γ x → N.L.SW Gc Γ (.succ x)
  | choice {Γ : Scope} {i : ID} {ars : List Nat} {alts : Nat → N.L} : InScope Γ i →
      (∀ k a, nth ars k = some a → N.L.SW Gc ((i, a) :: Γ) (alts k)) →
      N.L.SW Gc Γ (.choice i ars alts)
  | fail {Γ : Scope} : N.L.SW Gc Γ .fail
  | hole {Γ : Scope} {i : ID} : InScope Γ i → N.L.SW Gc Γ (.hole i)
  | guard {Γ : Scope} {g : ID} {c : Constraint} {x : N.L} : Gc Γ c → N.L.SW Gc Γ x →
      N.L.SW Gc Γ (.guard g c x)
  | cut {Γ : Scope} : N.L.SW Gc Γ .cut

theorem N.L.SW.weaken {Gc : Scope → Constraint → Prop} (hG : GcMono Gc) {Γ Γ' : Scope}
    {t : N.L} (hs : Scope.Sub Γ Γ') (h : N.L.SW Gc Γ t) : N.L.SW Gc Γ' t := by
  induction h generalizing Γ' with
  | zero => exact .zero
  | succ _ ih => exact .succ (ih hs)
  | choice hi _ ih => exact .choice (InScope.mono hs hi) fun k a h => ih k a h (hs.cons _)
  | fail => exact .fail
  | hole hi => exact .hole (InScope.mono hs hi)
  | guard hc _ ih => exact .guard (hG _ _ _ hs hc) (ih hs)
  | cut => exact .cut

instance : ScopeShape N.L := ⟨N.L.SW, N.L.SW.weaken, .choice, .fail, .cut, .guard⟩

theorem N.L.good_iff {Γ : Scope} {t : N.L} : N.L.Good Γ t ↔ N.L.SW GuardOK Γ t := by
  constructor
  · intro h
    induction h with
    | zero => exact .zero
    | succ _ ih => exact .succ ih
    | choice hi _ ih => exact .choice hi ih
    | fail => exact .fail
    | hole hi => exact .hole hi
    | guard hc _ ih => exact .guard hc ih
    | cut => exact .cut
  · intro h
    induction h with
    | zero => exact .zero
    | succ _ ih => exact .succ ih
    | choice hi _ ih => exact .choice hi ih
    | fail => exact .fail
    | hole hi => exact .hole hi
    | guard hc _ ih => exact .guard hc ih
    | cut => exact .cut

theorem N.L.scoped_iff {Γ : Scope} {t : N.L} :
    N.L.Scoped Γ t ↔ N.L.SW Constraint.Scoped Γ t := by
  constructor
  · intro h
    induction h with
    | zero => exact .zero
    | succ _ ih => exact .succ ih
    | choice hi _ ih => exact .choice hi ih
    | fail => exact .fail
    | hole hi => exact .hole hi
    | guard hc _ ih => exact .guard hc ih
    | cut => exact .cut
  · intro h
    induction h with
    | zero => exact .zero
    | succ _ ih => exact .succ ih
    | choice hi _ ih => exact .choice hi ih
    | fail => exact .fail
    | hole hi => exact .hole hi
    | guard hc _ ih => exact .guard hc ih
    | cut => exact .cut

/-! ### `Bool.L` -/

/-- `Bool.L` terms scoped with guard condition `Gc`. -/
inductive Bool.L.SW (Gc : Scope → Constraint → Prop) : Scope → Bool.L → Prop
  | false {Γ : Scope} : Bool.L.SW Gc Γ .false
  | true {Γ : Scope} : Bool.L.SW Gc Γ .true
  | choice {Γ : Scope} {i : ID} {ars : List Nat} {alts : Nat → Bool.L} : InScope Γ i →
      (∀ k a, nth ars k = some a → Bool.L.SW Gc ((i, a) :: Γ) (alts k)) →
      Bool.L.SW Gc Γ (.choice i ars alts)
  | fail {Γ : Scope} : Bool.L.SW Gc Γ .fail
  | hole {Γ : Scope} {i : ID} : InScope Γ i → Bool.L.SW Gc Γ (.hole i)
  | guard {Γ : Scope} {g : ID} {c : Constraint} {x : Bool.L} : Gc Γ c → Bool.L.SW Gc Γ x →
      Bool.L.SW Gc Γ (.guard g c x)
  | cut {Γ : Scope} : Bool.L.SW Gc Γ .cut

theorem Bool.L.SW.weaken {Gc : Scope → Constraint → Prop} (hG : GcMono Gc) {Γ Γ' : Scope}
    {t : Bool.L} (hs : Scope.Sub Γ Γ') (h : Bool.L.SW Gc Γ t) : Bool.L.SW Gc Γ' t := by
  induction h generalizing Γ' with
  | false => exact .false
  | true => exact .true
  | choice hi _ ih => exact .choice (InScope.mono hs hi) fun k a h => ih k a h (hs.cons _)
  | fail => exact .fail
  | hole hi => exact .hole (InScope.mono hs hi)
  | guard hc _ ih => exact .guard (hG _ _ _ hs hc) (ih hs)
  | cut => exact .cut

instance : ScopeShape Bool.L := ⟨Bool.L.SW, Bool.L.SW.weaken, .choice, .fail, .cut, .guard⟩

theorem Bool.L.good_iff {Γ : Scope} {t : Bool.L} : Bool.L.Good Γ t ↔ Bool.L.SW GuardOK Γ t := by
  constructor
  · intro h
    induction h with
    | false => exact .false
    | true => exact .true
    | choice hi _ ih => exact .choice hi ih
    | fail => exact .fail
    | hole hi => exact .hole hi
    | guard hc _ ih => exact .guard hc ih
    | cut => exact .cut
  · intro h
    induction h with
    | false => exact .false
    | true => exact .true
    | choice hi _ ih => exact .choice hi ih
    | fail => exact .fail
    | hole hi => exact .hole hi
    | guard hc _ ih => exact .guard hc ih
    | cut => exact .cut

theorem Bool.L.scoped_iff {Γ : Scope} {t : Bool.L} :
    Bool.L.Scoped Γ t ↔ Bool.L.SW Constraint.Scoped Γ t := by
  constructor
  · intro h
    induction h with
    | false => exact .false
    | true => exact .true
    | choice hi _ ih => exact .choice hi ih
    | fail => exact .fail
    | hole hi => exact .hole hi
    | guard hc _ ih => exact .guard hc ih
    | cut => exact .cut
  · intro h
    induction h with
    | false => exact .false
    | true => exact .true
    | choice hi _ ih => exact .choice hi ih
    | fail => exact .fail
    | hole hi => exact .hole hi
    | guard hc _ ih => exact .guard hc ih
    | cut => exact .cut

/-! ## The laws of `known`, per argument type -/

/-- The fuel `known` needs to make a term known under a valuation (A5). -/
class FuelNeed (L : Type) where
  need : Valuation → L → Nat

/-- The facts about `known` at one argument type from which A1–A5 follow for every rigid
lift. -/
class KnownLaws (L P : Type) [NonDet L] [Known L P] [Embed P L] [ApproxOrder L]
    [Semantics L P] [ScopeShape L] [FuelNeed L] : Prop where
  /-- A1: a known argument is passed on unchanged, at every fuel. -/
  known_embed : ∀ {R : Type} [NonDet R] (n : Nat) (a : P) (κ : P → R),
    known n (embed a : L) κ = κ a
  /-- A2: argument-monotone. -/
  known_mono : ∀ {R : Type} [NonDet R] [ApproxOrder R] [MonoTarget R] {n m : Nat}
    {x x' : L} {κ κ' : P → R}, n ≤ m → ApproxOrder.le x x' →
    (∀ a, ApproxOrder.le (κ a) (κ' a)) → ApproxOrder.le (known n x κ) (known m x' κ')
  /-- A3: scoped arguments and continuations scoped in every larger scope give a scoped
  result. -/
  known_sw : ∀ {Gc : Scope → Constraint → Prop}, GcMono Gc → ∀ {R : Type} [NonDet R]
    [ScopeShape R] {Γ : Scope} {n : Nat} {x : L} {κ : P → R}, ScopeShape.SW Gc Γ x →
    (∀ Γ', Scope.Sub Γ Γ' → ∀ a, ScopeShape.SW Gc Γ' (κ a)) →
    ScopeShape.SW Gc Γ (known n x κ)
  /-- A4: a value of the result comes from a value of the argument. -/
  known_sound : ∀ {R β : Type} [NonDet R] [Semantics R β] [SemTarget R β] {σ : Valuation},
    Coherent σ → ∀ {n : Nat} {x : L} {κ : P → R} {v : β},
    Semantics.sem σ (known n x κ) = .value v →
    ∃ a, Semantics.sem σ x = .value a ∧ Semantics.sem σ (κ a) = .value v
  /-- A5: with enough fuel, the result is the continuation at the argument's value. -/
  known_complete : ∀ {R β : Type} [NonDet R] [Semantics R β] [SemTarget R β]
    {σ : Valuation}, Coherent σ → ∀ {n : Nat} {x : L} {κ : P → R} {a : P},
    Semantics.sem σ x = .value a → FuelNeed.need σ x ≤ n →
    Semantics.sem σ (known n x κ) = Semantics.sem σ (κ a)

/-- The facts about `embed` at one result type. -/
class EmbedLaws (P L : Type) [NonDet L] [Embed P L] [Semantics L P] [ScopeShape L] : Prop where
  sem_embed : ∀ (σ : Valuation) (b : P), Semantics.sem σ (embed b : L) = .value b
  sw_embed : ∀ (Gc : Scope → Constraint → Prop) (Γ : Scope) (b : P),
    ScopeShape.SW Gc Γ (embed b : L)

/-! ## `N.L` arguments -/

namespace N.L

/-- The fuel `N.L.known` needs under `σ` (A5): along the branches `σ` takes, a hole valued
`a` needs `a + 1`. -/
def need (σ : Valuation) : N.L → Nat
  | .zero => 0
  | .succ x => need σ x
  | .choice i ars alts => match choose σ i ars with
    | some k => need σ (alts k)
    | none => 0
  | .fail => 0
  | .hole i => match decode (σ i) with
    | some a => a + 1
    | none => 0
  | .guard _ _ x => need σ x
  | .cut => 0

section Laws

variable {R : Type} [NonDet R]

theorem knownG_embed (k : N.L → (Nat → R) → R) (a : Nat) :
    ∀ κ : Nat → R, knownG k (ofNat a) κ = κ a := by
  induction a with
  | zero => intro κ; rfl
  | succ a ih => intro κ; exact ih (fun b => κ (b + 1))

theorem known_embed (n a : Nat) (κ : Nat → R) : known n (ofNat a) κ = κ a := by
  cases n <;> exact knownG_embed _ a κ

theorem narrow_le [ApproxOrder R] [MonoTarget R] (i : ID) {k k' : N.L → R}
    (h : ∀ t, ApproxOrder.le (k t) (k' t)) : ApproxOrder.le (narrow i k) (narrow i k') :=
  MonoTarget.choice_le fun
    | 0 => h _
    | 1 => h _
    | _ + 2 => MonoTarget.fail_le

theorem knownG_mono [ApproxOrder R] [MonoTarget R] {k k' : N.L → (Nat → R) → R}
    (hk : ∀ t (κ κ' : Nat → R), (∀ a, ApproxOrder.le (κ a) (κ' a)) →
      ApproxOrder.le (k t κ) (k' t κ'))
    {x x' : N.L} (hx : x ⊑ x') :
    ∀ {κ κ' : Nat → R}, (∀ a, ApproxOrder.le (κ a) (κ' a)) →
      ApproxOrder.le (knownG k x κ) (knownG k' x' κ') := by
  induction hx with
  | cut t => intro _ _ _; exact MonoTarget.cut_le _
  | zero => intro _ _ h; exact h 0
  | succ _ ih => intro _ _ h; exact ih fun a => h (a + 1)
  | choice _ ih => intro _ _ h; exact MonoTarget.choice_le fun j => ih j h
  | fail => intro _ _ _; exact MonoTarget.fail_le
  | hole i => intro _ _ h; exact narrow_le i fun t => hk t _ _ h
  | guard _ ih => intro _ _ h; exact MonoTarget.guard_le (ih h)

theorem known_mono [ApproxOrder R] [MonoTarget R] :
    ∀ {n m : Nat} {x x' : N.L} {κ κ' : Nat → R}, n ≤ m → x ⊑ x' →
      (∀ a, ApproxOrder.le (κ a) (κ' a)) → ApproxOrder.le (known n x κ) (known m x' κ')
  | 0, m, _, _, _, _, _, hx, h => by
    cases m <;>
      exact knownG_mono (fun _ _ _ _ => MonoTarget.cut_le _) hx h
  | _ + 1, 0, _, _, _, _, hnm, _, _ => absurd hnm (by omega)
  | n + 1, m + 1, _, _, _, _, hnm, hx, h =>
    knownG_mono (fun t _ _ hκ => known_mono (Nat.le_of_succ_le_succ hnm) (Approx.refl t) hκ)
      hx h

theorem narrow_sw {Gc : Scope → Constraint → Prop} [ScopeShape R] {Γ : Scope} {i : ID}
    (hi : InScope Γ i) {k : N.L → R}
    (hk : ∀ a t, SW Gc ((i, a) :: Γ) t → ScopeShape.SW Gc ((i, a) :: Γ) (k t)) :
    ScopeShape.SW Gc Γ (narrow i k) := by
  refine ScopeShape.choice hi fun q a h => ?_
  match q, h with
  | 0, h => cases h; exact hk _ _ .zero
  | 1, h =>
    cases h
    exact hk _ _ (.succ (.hole ⟨InScope.cons _ hi, 1, List.mem_cons_self, Nat.zero_lt_one⟩))

theorem knownG_sw {Gc : Scope → Constraint → Prop} [ScopeShape R]
    {k : N.L → (Nat → R) → R}
    (hk : ∀ Γ t (κ : Nat → R), SW Gc Γ t →
      (∀ Γ', Scope.Sub Γ Γ' → ∀ a, ScopeShape.SW Gc Γ' (κ a)) → ScopeShape.SW Gc Γ (k t κ))
    {Γ : Scope} {x : N.L} (hx : SW Gc Γ x) :
    ∀ {κ : Nat → R}, (∀ Γ', Scope.Sub Γ Γ' → ∀ a, ScopeShape.SW Gc Γ' (κ a)) →
      ScopeShape.SW Gc Γ (knownG k x κ) := by
  induction hx with
  | zero => intro _ h; exact h _ (Scope.Sub.refl _) 0
  | succ _ ih => intro _ h; exact ih fun Γ' hs a => h Γ' hs (a + 1)
  | choice hi _ ih =>
    intro _ h
    exact ScopeShape.choice hi fun j a hj => ih j a hj fun Γ' hs => h Γ' (hs.tail _)
  | fail => intro _ _; exact ScopeShape.fail
  | hole hi =>
    intro _ h
    exact narrow_sw hi fun a t ht => hk _ t _ ht fun Γ' hs => h Γ' (hs.tail _)
  | guard hc _ ih => intro _ h; exact ScopeShape.guard hc (ih h)
  | cut => intro _ _; exact ScopeShape.cut

theorem known_sw {Gc : Scope → Constraint → Prop} [ScopeShape R] :
    ∀ {n : Nat} {Γ : Scope} {x : N.L} {κ : Nat → R}, SW Gc Γ x →
      (∀ Γ', Scope.Sub Γ Γ' → ∀ a, ScopeShape.SW Gc Γ' (κ a)) →
      ScopeShape.SW Gc Γ (known n x κ)
  | 0, _, _, _, hx, h => knownG_sw (fun _ _ _ _ _ => ScopeShape.cut) hx h
  | n + 1, _, _, _, hx, h => knownG_sw (fun _ _ _ ht hκ => known_sw (n := n) ht hκ) hx h

/-- Decoding a hole valued `0`. -/
theorem decode_zero {g : GTerm} (h : decode g = some 0) : g = .app 0 [] := by
  match g, h with
  | .app 0 [], _ => rfl
  | .app 1 [g'], h =>
    simp only [decode, Option.map_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    exact absurd h (Nat.succ_ne_zero _)

/-- Decoding a hole valued `a + 1`. -/
theorem decode_succ {g : GTerm} {a : Nat} (h : decode g = some (a + 1)) :
    ∃ g', g = .app 1 [g'] ∧ decode g' = some a := by
  match g, h with
  | .app 0 [], h => cases h
  | .app 1 [g'], h =>
    simp only [decode, Option.map_eq_some_iff] at h
    obtain ⟨b, hb, h⟩ := h
    cases h
    exact ⟨g', rfl, hb⟩

theorem decode_app_one (g : GTerm) : decode (.app 1 [g]) = (decode g).map (· + 1) := rfl

variable {β : Type} [Semantics R β] [SemTarget R β]

/-- A value of a narrowed hole comes from a branch `t` whose value is the hole's. -/
theorem narrow_sound {σ : Valuation} (hσ : Coherent σ) {i : ID} {k : N.L → R} {v : β}
    (h : Semantics.sem σ (narrow i k) = .value v) :
    ∃ t, (∀ a, sem σ t = .value a → sem σ (.hole i) = .value a) ∧
      Semantics.sem σ (k t) = .value v := by
  obtain ⟨q, hq, h⟩ := sem_choice_value h
  obtain ⟨hidx, har⟩ := choose_some hq
  match q, har, h with
  | 0, har, h =>
    refine ⟨.zero, fun a ha => ?_, h⟩
    cases ha
    cases hσ' : σ i with
    | app j as =>
      rw [hσ'] at hidx har
      simp only [GTerm.index_app] at hidx
      subst hidx
      cases as with
      | nil => show Sem.ofOption (decode (σ i)) = _; rw [hσ']; rfl
      | cons _ _ =>
        have := Option.some.inj har
        simp only [GTerm.arity_app, List.length_cons] at this
        exfalso; omega
  | 1, har, h =>
    refine ⟨.succ (.hole (i.child 0)), fun a ha => ?_, h⟩
    cases hσ' : σ i with
    | app j as =>
      rw [hσ'] at hidx har
      simp only [GTerm.index_app] at hidx
      subst hidx
      match as, har with
      | [g], _ =>
        have hg : g = σ (.arg 0 i) := by
          have := hσ i 0 (by rw [hσ']; simp)
          simpa [hσ'] using this
        show Sem.ofOption (decode (σ i)) = _
        rw [hσ', decode_app_one, hg]
        simp only [sem, Sem.map, ID.child] at ha
        revert ha
        cases decode (σ (.arg 0 i)) <;> simp [Sem.ofOption]
  | q + 2, _, h => exact absurd h sem_fail_ne

theorem knownG_sound {σ : Valuation} (hσ : Coherent σ) {k : N.L → (Nat → R) → R}
    (hk : ∀ t (κ : Nat → R) (v : β), Semantics.sem σ (k t κ) = .value v →
      ∃ a, sem σ t = .value a ∧ Semantics.sem σ (κ a) = .value v) :
    ∀ (x : N.L) {κ : Nat → R} {v : β}, Semantics.sem σ (knownG k x κ) = .value v →
      ∃ a, sem σ x = .value a ∧ Semantics.sem σ (κ a) = .value v
  | .zero, _, _, h => ⟨0, rfl, h⟩
  | .succ x, _, _, h => by
    obtain ⟨a, ha, h⟩ := knownG_sound hσ hk x h
    exact ⟨a + 1, by simp [sem, ha, Sem.map], h⟩
  | .choice i ars alts, _, _, h => by
    obtain ⟨q, hq, h⟩ := sem_choice_value h
    obtain ⟨a, ha, h⟩ := knownG_sound hσ hk (alts q) h
    exact ⟨a, by simp [sem, hq, ha], h⟩
  | .fail, _, _, h => absurd h sem_fail_ne
  | .hole i, _, _, h => by
    obtain ⟨t, ht, h⟩ := narrow_sound hσ h
    obtain ⟨a, ha, h⟩ := hk t _ _ h
    exact ⟨a, ht a ha, h⟩
  | .guard g c x, _, _, h => by
    obtain ⟨hc, h⟩ := sem_guard_value h
    obtain ⟨a, ha, h⟩ := knownG_sound hσ hk x h
    exact ⟨a, by simp [sem, Constraint.gate_eq_of_holds hc, ha], h⟩
  | .cut, _, _, h => absurd h sem_cut_ne

theorem known_sound {σ : Valuation} (hσ : Coherent σ) :
    ∀ {n : Nat} {x : N.L} {κ : Nat → R} {v : β}, Semantics.sem σ (known n x κ) = .value v →
      ∃ a, sem σ x = .value a ∧ Semantics.sem σ (κ a) = .value v
  | 0, x, _, _, h => knownG_sound hσ (fun _ _ _ h => absurd h sem_cut_ne) x h
  | n + 1, x, _, _, h =>
    knownG_sound hσ (fun _ _ _ h => known_sound hσ (n := n) h) x h

theorem knownG_complete {σ : Valuation} (hσ : Coherent σ) {M : Nat}
    {k : N.L → (Nat → R) → R}
    (hk : ∀ t (κ : Nat → R) a, sem σ t = .value a → need σ t + 1 ≤ M →
      Semantics.sem σ (k t κ) = Semantics.sem σ (κ a)) :
    ∀ (x : N.L) {κ : Nat → R} {a : Nat}, sem σ x = .value a → need σ x ≤ M →
      Semantics.sem σ (knownG k x κ) = Semantics.sem σ (κ a)
  | .zero, _, _, h, _ => by cases h; rfl
  | .succ x, κ, a, h, hn => by
    simp only [sem] at h
    cases hx : sem σ x with
    | value b =>
      rw [hx] at h; cases h
      exact knownG_complete hσ hk x (κ := fun b => κ (b + 1)) hx hn
    | fail => rw [hx] at h; cases h
    | cut => rw [hx] at h; cases h
  | .choice i ars alts, κ, a, h, hn => by
    simp only [sem] at h
    split at h
    · rename_i q hq
      simp only [need, hq] at hn
      show Semantics.sem σ (NonDet.choice i ars _) = _
      rw [SemTarget.sem_choice, hq]
      exact knownG_complete hσ hk (alts q) h hn
    · cases h
  | .fail, _, _, h, _ => by cases h
  | .hole i, κ, a, h, hn => by
    simp only [sem] at h
    have hd : decode (σ i) = some a := by
      revert h; cases decode (σ i) <;> simp [Sem.ofOption]
    simp only [need, hd] at hn
    show Semantics.sem σ (NonDet.choice i _ _) = _
    rw [SemTarget.sem_choice]
    cases a with
    | zero =>
      have hg := decode_zero hd
      rw [choose_of (k := 0) (by rw [hg]; rfl) (by rw [hg]; rfl)]
      exact hk .zero κ 0 rfl (by simp [need]; omega)
    | succ a =>
      obtain ⟨g, hg, hg'⟩ := decode_succ hd
      rw [choose_of (k := 1) (by rw [hg]; rfl) (by rw [hg]; rfl)]
      have hga : g = σ (.arg 0 i) := by
        have := hσ i 0 (by rw [hg]; simp)
        simpa [hg] using this
      subst hga
      refine hk (.succ (.hole (i.child 0))) κ (a + 1) ?_ ?_
      · simp [sem, ID.child, hg', Sem.ofOption, Sem.map]
      · simp [need, ID.child, hg']; omega
  | .guard g c x, κ, a, h, hn => by
    simp only [sem] at h
    obtain ⟨hc, h⟩ := Constraint.gate_value h
    · show Semantics.sem σ (NonDet.guard g c _) = _
      rw [SemTarget.sem_guard, Constraint.gate_eq_of_holds hc]
      exact knownG_complete hσ hk x h hn
  | .cut, _, _, h, _ => by cases h

theorem known_complete {σ : Valuation} (hσ : Coherent σ) :
    ∀ {n : Nat} {x : N.L} {κ : Nat → R} {a : Nat}, sem σ x = .value a → need σ x ≤ n →
      Semantics.sem σ (known n x κ) = Semantics.sem σ (κ a)
  | 0, x, _, _, h, hn =>
    knownG_complete hσ (M := 0) (fun _ _ _ _ h => absurd h (by omega)) x h hn
  | n + 1, x, _, _, h, hn =>
    knownG_complete hσ (M := n + 1)
      (fun _ _ _ ht hn => known_complete hσ (n := n) ht (by omega)) x h hn

end Laws

end N.L

instance : FuelNeed N.L := ⟨N.L.need⟩

instance : KnownLaws N.L Nat where
  known_embed := N.L.known_embed
  known_mono := N.L.known_mono
  known_sw _ := N.L.known_sw
  known_sound := N.L.known_sound
  known_complete := N.L.known_complete

instance : EmbedLaws Nat N.L where
  sem_embed σ b := by
    show N.L.sem σ (N.L.ofNat b) = _
    induction b with
    | zero => rfl
    | succ b ih => simp [N.L.ofNat, N.L.sem, ih, Sem.map]
  sw_embed Gc Γ b := by
    show N.L.SW Gc Γ (N.L.ofNat b)
    induction b with
    | zero => exact .zero
    | succ b ih => exact .succ ih

/-! ## `Bool.L` arguments -/

namespace Bool.L

/-- The fuel `Bool.L.known` needs under `σ` (A5): 1 if a hole is met along the branches
`σ` takes, else 0. -/
def need (σ : Valuation) : Bool.L → Nat
  | .false => 0
  | .true => 0
  | .choice i ars alts => match choose σ i ars with
    | some k => need σ (alts k)
    | none => 0
  | .fail => 0
  | .hole _ => 1
  | .guard _ _ x => need σ x
  | .cut => 0

section Laws

variable {R : Type} [NonDet R]

theorem known_embed (n : Nat) (a : Bool) (κ : Bool → R) : known n (ofBool a) κ = κ a := by
  cases n <;> cases a <;> rfl

theorem narrow_le [ApproxOrder R] [MonoTarget R] (i : ID) {k k' : Bool.L → R}
    (h : ∀ t, ApproxOrder.le (k t) (k' t)) : ApproxOrder.le (narrow i k) (narrow i k') :=
  MonoTarget.choice_le fun
    | 0 => h _
    | 1 => h _
    | _ + 2 => MonoTarget.fail_le

theorem knownG_mono [ApproxOrder R] [MonoTarget R] {k k' : Bool.L → (Bool → R) → R}
    (hk : ∀ t (κ κ' : Bool → R), (∀ a, ApproxOrder.le (κ a) (κ' a)) →
      ApproxOrder.le (k t κ) (k' t κ'))
    {x x' : Bool.L} (hx : x ⊑ᵇ x') :
    ∀ {κ κ' : Bool → R}, (∀ a, ApproxOrder.le (κ a) (κ' a)) →
      ApproxOrder.le (knownG k x κ) (knownG k' x' κ') := by
  induction hx with
  | cut t => intro _ _ _; exact MonoTarget.cut_le _
  | false => intro _ _ h; exact h _
  | true => intro _ _ h; exact h _
  | choice _ ih => intro _ _ h; exact MonoTarget.choice_le fun j => ih j h
  | fail => intro _ _ _; exact MonoTarget.fail_le
  | hole i => intro _ _ h; exact narrow_le i fun t => hk t _ _ h
  | guard _ ih => intro _ _ h; exact MonoTarget.guard_le (ih h)

theorem known_mono [ApproxOrder R] [MonoTarget R] :
    ∀ {n m : Nat} {x x' : Bool.L} {κ κ' : Bool → R}, n ≤ m → x ⊑ᵇ x' →
      (∀ a, ApproxOrder.le (κ a) (κ' a)) → ApproxOrder.le (known n x κ) (known m x' κ')
  | 0, m, _, _, _, _, _, hx, h => by
    cases m <;>
      exact knownG_mono (fun _ _ _ _ => MonoTarget.cut_le _) hx h
  | _ + 1, 0, _, _, _, _, hnm, _, _ => absurd hnm (by omega)
  | n + 1, m + 1, _, _, _, _, hnm, hx, h =>
    knownG_mono (fun t _ _ hκ => known_mono (Nat.le_of_succ_le_succ hnm) (Approx.refl t) hκ)
      hx h

theorem narrow_sw {Gc : Scope → Constraint → Prop} [ScopeShape R] {Γ : Scope} {i : ID}
    (hi : InScope Γ i) {k : Bool.L → R}
    (hk : ∀ a t, SW Gc ((i, a) :: Γ) t → ScopeShape.SW Gc ((i, a) :: Γ) (k t)) :
    ScopeShape.SW Gc Γ (narrow i k) := by
  refine ScopeShape.choice hi fun q a h => ?_
  match q, h with
  | 0, h => cases h; exact hk _ _ .false
  | 1, h => cases h; exact hk _ _ .true

theorem knownG_sw {Gc : Scope → Constraint → Prop} [ScopeShape R]
    {k : Bool.L → (Bool → R) → R}
    (hk : ∀ Γ t (κ : Bool → R), SW Gc Γ t →
      (∀ Γ', Scope.Sub Γ Γ' → ∀ a, ScopeShape.SW Gc Γ' (κ a)) → ScopeShape.SW Gc Γ (k t κ))
    {Γ : Scope} {x : Bool.L} (hx : SW Gc Γ x) :
    ∀ {κ : Bool → R}, (∀ Γ', Scope.Sub Γ Γ' → ∀ a, ScopeShape.SW Gc Γ' (κ a)) →
      ScopeShape.SW Gc Γ (knownG k x κ) := by
  induction hx with
  | false => intro _ h; exact h _ (Scope.Sub.refl _) _
  | true => intro _ h; exact h _ (Scope.Sub.refl _) _
  | choice hi _ ih =>
    intro _ h
    exact ScopeShape.choice hi fun j a hj => ih j a hj fun Γ' hs => h Γ' (hs.tail _)
  | fail => intro _ _; exact ScopeShape.fail
  | hole hi =>
    intro _ h
    exact narrow_sw hi fun a t ht => hk _ t _ ht fun Γ' hs => h Γ' (hs.tail _)
  | guard hc _ ih => intro _ h; exact ScopeShape.guard hc (ih h)
  | cut => intro _ _; exact ScopeShape.cut

theorem known_sw {Gc : Scope → Constraint → Prop} [ScopeShape R] :
    ∀ {n : Nat} {Γ : Scope} {x : Bool.L} {κ : Bool → R}, SW Gc Γ x →
      (∀ Γ', Scope.Sub Γ Γ' → ∀ a, ScopeShape.SW Gc Γ' (κ a)) →
      ScopeShape.SW Gc Γ (known n x κ)
  | 0, _, _, _, hx, h => knownG_sw (fun _ _ _ _ _ => ScopeShape.cut) hx h
  | n + 1, _, _, _, hx, h => knownG_sw (fun _ _ _ ht hκ => known_sw (n := n) ht hκ) hx h

variable {β : Type} [Semantics R β] [SemTarget R β]

/-- A value of a narrowed hole comes from a branch `t` whose value is the hole's. -/
theorem narrow_sound {σ : Valuation} {i : ID} {k : Bool.L → R} {v : β}
    (h : Semantics.sem σ (narrow i k) = .value v) :
    ∃ t, (∀ a, sem σ t = .value a → sem σ (.hole i) = .value a) ∧
      Semantics.sem σ (k t) = .value v := by
  obtain ⟨q, hq, h⟩ := sem_choice_value h
  obtain ⟨hidx, har⟩ := choose_some hq
  match q, har, h with
  | 0, har, h =>
    refine ⟨.false, fun a ha => ?_, h⟩
    cases ha
    cases hσ' : σ i with
    | app j as =>
      rw [hσ'] at hidx har
      simp only [GTerm.index_app] at hidx
      subst hidx
      cases as with
      | nil => show Sem.ofOption (decode (σ i)) = _; rw [hσ']; rfl
      | cons _ _ =>
        have := Option.some.inj har
        simp only [GTerm.arity_app, List.length_cons] at this
        exfalso; omega
  | 1, har, h =>
    refine ⟨.true, fun a ha => ?_, h⟩
    cases ha
    cases hσ' : σ i with
    | app j as =>
      rw [hσ'] at hidx har
      simp only [GTerm.index_app] at hidx
      subst hidx
      cases as with
      | nil => show Sem.ofOption (decode (σ i)) = _; rw [hσ']; rfl
      | cons _ _ =>
        have := Option.some.inj har
        simp only [GTerm.arity_app, List.length_cons] at this
        exfalso; omega
  | q + 2, _, h => exact absurd h sem_fail_ne

theorem knownG_sound {k : Bool.L → (Bool → R) → R} {σ : Valuation}
    (hk : ∀ t (κ : Bool → R) (v : β), Semantics.sem σ (k t κ) = .value v →
      ∃ a, sem σ t = .value a ∧ Semantics.sem σ (κ a) = .value v) :
    ∀ (x : Bool.L) {κ : Bool → R} {v : β}, Semantics.sem σ (knownG k x κ) = .value v →
      ∃ a, sem σ x = .value a ∧ Semantics.sem σ (κ a) = .value v
  | .false, _, _, h => ⟨_, rfl, h⟩
  | .true, _, _, h => ⟨_, rfl, h⟩
  | .choice i ars alts, _, _, h => by
    obtain ⟨q, hq, h⟩ := sem_choice_value h
    obtain ⟨a, ha, h⟩ := knownG_sound hk (alts q) h
    exact ⟨a, by simp [sem, hq, ha], h⟩
  | .fail, _, _, h => absurd h sem_fail_ne
  | .hole i, _, _, h => by
    obtain ⟨t, ht, h⟩ := narrow_sound h
    obtain ⟨a, ha, h⟩ := hk t _ _ h
    exact ⟨a, ht a ha, h⟩
  | .guard g c x, _, _, h => by
    obtain ⟨hc, h⟩ := sem_guard_value h
    obtain ⟨a, ha, h⟩ := knownG_sound hk x h
    exact ⟨a, by simp [sem, Constraint.gate_eq_of_holds hc, ha], h⟩
  | .cut, _, _, h => absurd h sem_cut_ne

theorem known_sound {σ : Valuation} (_ : Coherent σ) :
    ∀ {n : Nat} {x : Bool.L} {κ : Bool → R} {v : β}, Semantics.sem σ (known n x κ) = .value v →
      ∃ a, sem σ x = .value a ∧ Semantics.sem σ (κ a) = .value v
  | 0, x, _, _, h => knownG_sound (fun _ _ _ h => absurd h sem_cut_ne) x h
  | n + 1, x, _, _, h =>
    knownG_sound (fun _ _ _ h => known_sound ‹_› (n := n) h) x h

theorem knownG_complete {σ : Valuation} {M : Nat}
    {k : Bool.L → (Bool → R) → R}
    (hk : ∀ t (κ : Bool → R) a, sem σ t = .value a → need σ t + 1 ≤ M →
      Semantics.sem σ (k t κ) = Semantics.sem σ (κ a)) :
    ∀ (x : Bool.L) {κ : Bool → R} {a : Bool}, sem σ x = .value a → need σ x ≤ M →
      Semantics.sem σ (knownG k x κ) = Semantics.sem σ (κ a)
  | .false, _, _, h, _ => by cases h; rfl
  | .true, _, _, h, _ => by cases h; rfl
  | .choice i ars alts, κ, a, h, hn => by
    simp only [sem] at h
    split at h
    · rename_i q hq
      simp only [need, hq] at hn
      show Semantics.sem σ (NonDet.choice i ars _) = _
      rw [SemTarget.sem_choice, hq]
      exact knownG_complete hk (alts q) h hn
    · cases h
  | .fail, _, _, h, _ => by cases h
  | .hole i, κ, a, h, hn => by
    simp only [sem] at h
    have hd : decode (σ i) = some a := by
      revert h; cases decode (σ i) <;> simp [Sem.ofOption]
    simp only [need] at hn
    show Semantics.sem σ (NonDet.choice i _ _) = _
    rw [SemTarget.sem_choice]
    have hg : σ i = .app (if a then 1 else 0) [] := by
      revert hd
      cases σ i with
      | app j as =>
        match j, as with
        | 0, [] => cases a <;> simp [decode]
        | 1, [] => cases a <;> simp [decode]
        | 0, _ :: _ => simp [decode]
        | 1, _ :: _ => simp [decode]
        | _ + 2, _ => simp [decode]
    cases a with
    | false =>
      rw [choose_of (k := 0) (by rw [hg]; rfl) (by rw [hg]; rfl)]
      exact hk .false κ _ rfl (by simp [need]; omega)
    | true =>
      rw [choose_of (k := 1) (by rw [hg]; rfl) (by rw [hg]; rfl)]
      exact hk .true κ _ rfl (by simp [need]; omega)
  | .guard g c x, κ, a, h, hn => by
    simp only [sem] at h
    obtain ⟨hc, h⟩ := Constraint.gate_value h
    · show Semantics.sem σ (NonDet.guard g c _) = _
      rw [SemTarget.sem_guard, Constraint.gate_eq_of_holds hc]
      exact knownG_complete hk x h hn
  | .cut, _, _, h, _ => by cases h

theorem known_complete {σ : Valuation} (_ : Coherent σ) :
    ∀ {n : Nat} {x : Bool.L} {κ : Bool → R} {a : Bool}, sem σ x = .value a → need σ x ≤ n →
      Semantics.sem σ (known n x κ) = Semantics.sem σ (κ a)
  | 0, x, _, _, h, hn =>
    knownG_complete (M := 0) (fun _ _ _ _ h => absurd h (by omega)) x h hn
  | n + 1, x, _, _, h, hn =>
    knownG_complete (M := n + 1)
      (fun _ _ _ ht hn => known_complete ‹_› (n := n) ht (by omega)) x h hn

end Laws

end Bool.L

instance : FuelNeed Bool.L := ⟨Bool.L.need⟩

instance : KnownLaws Bool.L Bool where
  known_embed := Bool.L.known_embed
  known_mono := Bool.L.known_mono
  known_sw _ := Bool.L.known_sw
  known_sound := Bool.L.known_sound
  known_complete := Bool.L.known_complete

instance : EmbedLaws Bool Bool.L where
  sem_embed σ b := by cases b <;> rfl
  sw_embed Gc Γ b := by
    cases b
    · exact Bool.L.SW.false
    · exact Bool.L.SW.true

/-! ## `Good` and `Scoped` as instances of `SW` -/

/-- The goodness and scoping predicates of `Completeness.lean` and `Meaning.lean`, as the
two instances of `SW` (A3). -/
class GoodScoped (L : Type) [NonDet L] [ScopeShape L] where
  Good : Scope → L → Prop
  Scoped : Scope → L → Prop
  good_iff : ∀ {Γ : Scope} {t : L}, Good Γ t ↔ ScopeShape.SW GuardOK Γ t
  scoped_iff : ∀ {Γ : Scope} {t : L}, Scoped Γ t ↔ ScopeShape.SW Constraint.Scoped Γ t

instance : GoodScoped N.L := ⟨N.L.Good, N.L.Scoped, N.L.good_iff, N.L.scoped_iff⟩
instance : GoodScoped Bool.L := ⟨Bool.L.Good, Bool.L.Scoped, Bool.L.good_iff, Bool.L.scoped_iff⟩

/-! ## The theorems for the rigid lifts -/

section Theorems

variable {A B C AL BL CL : Type}
  [NonDet AL] [Known AL A] [Embed A AL] [ApproxOrder AL] [Semantics AL A] [ScopeShape AL]
  [FuelNeed AL] [KnownLaws AL A]
  [NonDet BL] [Known BL B] [Embed B BL] [ApproxOrder BL] [Semantics BL B] [ScopeShape BL]
  [FuelNeed BL] [KnownLaws BL B]
  [NonDet CL] [Embed C CL]

/-! ### A1: adequacy -/

theorem rigid1_embed (f : A → C) (n : Nat) (a : A) :
    (rigid1 f n (embed a : AL) : CL) = embed (f a) :=
  KnownLaws.known_embed n a _

theorem rigid2_embed (f : A → B → C) (n : Nat) (a : A) (b : B) :
    (rigid2 f n (embed a : AL) (embed b : BL) : CL) = embed (f a b) := by
  unfold rigid2
  rw [KnownLaws.known_embed, KnownLaws.known_embed]

theorem rigidDec_embed_pos {p : A → Prop} [DecidablePred p] (f : (a : A) → p a → C)
    (n : Nat) (a : A) (h : p a) : (rigidDec f n (embed a : AL) : CL) = embed (f a h) := by
  unfold rigidDec
  rw [KnownLaws.known_embed, dite_eq_left h]

theorem rigidDec_embed_neg {p : A → Prop} [DecidablePred p] (f : (a : A) → p a → C)
    (n : Nat) (a : A) (h : ¬ p a) : (rigidDec f n (embed a : AL) : CL) = NonDet.fail := by
  unfold rigidDec
  rw [KnownLaws.known_embed, dite_eq_right h]

theorem rigidDec2_embed_pos {p : A → B → Prop} [∀ a b, Decidable (p a b)]
    (f : (a : A) → (b : B) → p a b → C) (n : Nat) (a : A) (b : B) (h : p a b) :
    (rigidDec2 f n (embed a : AL) (embed b : BL) : CL) = embed (f a b h) := by
  unfold rigidDec2
  rw [KnownLaws.known_embed, KnownLaws.known_embed, dite_eq_left h]

theorem rigidDec2_embed_neg {p : A → B → Prop} [∀ a b, Decidable (p a b)]
    (f : (a : A) → (b : B) → p a b → C) (n : Nat) (a : A) (b : B) (h : ¬ p a b) :
    (rigidDec2 f n (embed a : AL) (embed b : BL) : CL) = NonDet.fail := by
  unfold rigidDec2
  rw [KnownLaws.known_embed, KnownLaws.known_embed, dite_eq_right h]

/-! ### A2: monotonicity, argument-monotone -/

section Mono

variable [ApproxOrder CL] [ApproxRefl CL] [MonoTarget CL]

theorem rigid1_mono (f : A → C) {n m : Nat} {x x' : AL} (hnm : n ≤ m)
    (hx : ApproxOrder.le x x') :
    ApproxOrder.le (rigid1 f n x : CL) (rigid1 f m x') :=
  KnownLaws.known_mono hnm hx fun _ => ApproxRefl.refl _

theorem rigid2_mono (f : A → B → C) {n m : Nat} {x x' : AL} {y y' : BL} (hnm : n ≤ m)
    (hx : ApproxOrder.le x x') (hy : ApproxOrder.le y y') :
    ApproxOrder.le (rigid2 f n x y : CL) (rigid2 f m x' y') :=
  KnownLaws.known_mono hnm hx fun _ =>
    KnownLaws.known_mono hnm hy fun _ => ApproxRefl.refl _

theorem rigidDec_mono {p : A → Prop} [DecidablePred p] (f : (a : A) → p a → C)
    {n m : Nat} {x x' : AL} (hnm : n ≤ m) (hx : ApproxOrder.le x x') :
    ApproxOrder.le (rigidDec f n x : CL) (rigidDec f m x') :=
  KnownLaws.known_mono hnm hx fun _ => ApproxRefl.refl _

theorem rigidDec2_mono {p : A → B → Prop} [∀ a b, Decidable (p a b)]
    (f : (a : A) → (b : B) → p a b → C) {n m : Nat} {x x' : AL} {y y' : BL} (hnm : n ≤ m)
    (hx : ApproxOrder.le x x') (hy : ApproxOrder.le y y') :
    ApproxOrder.le (rigidDec2 f n x y : CL) (rigidDec2 f m x' y') :=
  KnownLaws.known_mono hnm hx fun _ =>
    KnownLaws.known_mono hnm hy fun _ => ApproxRefl.refl _

end Mono

/-! ### A3: goodness and scoping -/

section Scoped

variable [ScopeShape CL] [Semantics CL C] [EmbedLaws C CL]
  {Gc : Scope → Constraint → Prop}

theorem rigid1_sw (hG : GcMono Gc) (f : A → C) (n : Nat) {Γ : Scope} {x : AL}
    (hx : ScopeShape.SW Gc Γ x) : ScopeShape.SW Gc Γ (rigid1 f n x : CL) :=
  KnownLaws.known_sw hG hx fun _ _ _ => EmbedLaws.sw_embed _ _ _

theorem rigid2_sw (hG : GcMono Gc) (f : A → B → C) (n : Nat) {Γ : Scope} {x : AL} {y : BL}
    (hx : ScopeShape.SW Gc Γ x) (hy : ScopeShape.SW Gc Γ y) :
    ScopeShape.SW Gc Γ (rigid2 f n x y : CL) :=
  KnownLaws.known_sw hG hx fun _ hs _ =>
    KnownLaws.known_sw hG (ScopeShape.weaken hG hs hy) fun _ _ _ => EmbedLaws.sw_embed _ _ _

theorem rigidDec_sw (hG : GcMono Gc) {p : A → Prop} [DecidablePred p]
    (f : (a : A) → p a → C) (n : Nat) {Γ : Scope} {x : AL} (hx : ScopeShape.SW Gc Γ x) :
    ScopeShape.SW Gc Γ (rigidDec f n x : CL) :=
  KnownLaws.known_sw hG hx fun _ _ a => by
    by_cases h : p a
    · rw [dite_eq_left h]; exact EmbedLaws.sw_embed _ _ _
    · rw [dite_eq_right h]; exact ScopeShape.fail

theorem rigidDec2_sw (hG : GcMono Gc) {p : A → B → Prop} [∀ a b, Decidable (p a b)]
    (f : (a : A) → (b : B) → p a b → C) (n : Nat) {Γ : Scope} {x : AL} {y : BL}
    (hx : ScopeShape.SW Gc Γ x) (hy : ScopeShape.SW Gc Γ y) :
    ScopeShape.SW Gc Γ (rigidDec2 f n x y : CL) :=
  KnownLaws.known_sw hG hx fun _ hs a =>
    KnownLaws.known_sw hG (ScopeShape.weaken hG hs hy) fun _ _ b => by
      by_cases h : p a b
      · rw [dite_eq_left h]; exact EmbedLaws.sw_embed _ _ _
      · rw [dite_eq_right h]; exact ScopeShape.fail

variable [GoodScoped AL] [GoodScoped BL] [GoodScoped CL]

/-- A3 for `Good` (what step 2d's composition needs). -/
theorem rigid1_good (f : A → C) (n : Nat) {Γ : Scope} {x : AL} (hx : GoodScoped.Good Γ x) :
    GoodScoped.Good Γ (rigid1 f n x : CL) :=
  GoodScoped.good_iff.2 (rigid1_sw GuardOK.mono f n (GoodScoped.good_iff.1 hx))

theorem rigid2_good (f : A → B → C) (n : Nat) {Γ : Scope} {x : AL} {y : BL}
    (hx : GoodScoped.Good Γ x) (hy : GoodScoped.Good Γ y) :
    GoodScoped.Good Γ (rigid2 f n x y : CL) :=
  GoodScoped.good_iff.2
    (rigid2_sw GuardOK.mono f n (GoodScoped.good_iff.1 hx) (GoodScoped.good_iff.1 hy))

theorem rigidDec_good {p : A → Prop} [DecidablePred p] (f : (a : A) → p a → C) (n : Nat)
    {Γ : Scope} {x : AL} (hx : GoodScoped.Good Γ x) :
    GoodScoped.Good Γ (rigidDec f n x : CL) :=
  GoodScoped.good_iff.2 (rigidDec_sw GuardOK.mono f n (GoodScoped.good_iff.1 hx))

/-- A3 for `Scoped` (G10). -/
theorem rigid1_scoped (f : A → C) (n : Nat) {Γ : Scope} {x : AL}
    (hx : GoodScoped.Scoped Γ x) : GoodScoped.Scoped Γ (rigid1 f n x : CL) :=
  GoodScoped.scoped_iff.2 (rigid1_sw Constraint.scoped_mono f n (GoodScoped.scoped_iff.1 hx))

theorem rigid2_scoped (f : A → B → C) (n : Nat) {Γ : Scope} {x : AL} {y : BL}
    (hx : GoodScoped.Scoped Γ x) (hy : GoodScoped.Scoped Γ y) :
    GoodScoped.Scoped Γ (rigid2 f n x y : CL) :=
  GoodScoped.scoped_iff.2 (rigid2_sw Constraint.scoped_mono f n
    (GoodScoped.scoped_iff.1 hx) (GoodScoped.scoped_iff.1 hy))

theorem rigidDec_scoped {p : A → Prop} [DecidablePred p] (f : (a : A) → p a → C) (n : Nat)
    {Γ : Scope} {x : AL} (hx : GoodScoped.Scoped Γ x) :
    GoodScoped.Scoped Γ (rigidDec f n x : CL) :=
  GoodScoped.scoped_iff.2 (rigidDec_sw Constraint.scoped_mono f n (GoodScoped.scoped_iff.1 hx))

end Scoped

/-! ### A4: soundness under a valuation -/

section Sound

variable [Semantics CL C] [SemTarget CL C] [ScopeShape CL] [EmbedLaws C CL]
  {σ : Valuation}

theorem rigid1_sound (hσ : Coherent σ) (f : A → C) {n : Nat} {x : AL} {v : C}
    (h : Semantics.sem σ (rigid1 f n x : CL) = .value v) :
    ∃ a, Semantics.sem σ x = .value a ∧ v = f a := by
  obtain ⟨a, ha, h⟩ := KnownLaws.known_sound hσ h
  rw [EmbedLaws.sem_embed] at h
  cases h
  exact ⟨a, ha, rfl⟩

theorem rigid2_sound (hσ : Coherent σ) (f : A → B → C) {n : Nat} {x : AL} {y : BL} {v : C}
    (h : Semantics.sem σ (rigid2 f n x y : CL) = .value v) :
    ∃ a b, Semantics.sem σ x = .value a ∧ Semantics.sem σ y = .value b ∧ v = f a b := by
  obtain ⟨a, ha, h⟩ := KnownLaws.known_sound hσ h
  obtain ⟨b, hb, h⟩ := KnownLaws.known_sound hσ h
  rw [EmbedLaws.sem_embed] at h
  cases h
  exact ⟨a, b, ha, hb, rfl⟩

theorem rigidDec_sound (hσ : Coherent σ) {p : A → Prop} [DecidablePred p]
    (f : (a : A) → p a → C) {n : Nat} {x : AL} {v : C}
    (h : Semantics.sem σ (rigidDec f n x : CL) = .value v) :
    ∃ a, ∃ hp : p a, Semantics.sem σ x = .value a ∧ v = f a hp := by
  obtain ⟨a, ha, h⟩ := KnownLaws.known_sound hσ h
  by_cases hp : p a
  · rw [dite_eq_left hp, EmbedLaws.sem_embed] at h
    cases h
    exact ⟨a, hp, ha, rfl⟩
  · rw [dite_eq_right hp] at h
    exact absurd h sem_fail_ne

theorem rigidDec2_sound (hσ : Coherent σ) {p : A → B → Prop} [∀ a b, Decidable (p a b)]
    (f : (a : A) → (b : B) → p a b → C) {n : Nat} {x : AL} {y : BL} {v : C}
    (h : Semantics.sem σ (rigidDec2 f n x y : CL) = .value v) :
    ∃ a b, ∃ hp : p a b, Semantics.sem σ x = .value a ∧ Semantics.sem σ y = .value b ∧
      v = f a b hp := by
  obtain ⟨a, ha, h⟩ := KnownLaws.known_sound hσ h
  obtain ⟨b, hb, h⟩ := KnownLaws.known_sound hσ h
  by_cases hp : p a b
  · rw [dite_eq_left hp, EmbedLaws.sem_embed] at h
    cases h
    exact ⟨a, b, hp, ha, hb, rfl⟩
  · rw [dite_eq_right hp] at h
    exact absurd h sem_fail_ne

/-! ### A5: completeness under a valuation -/

theorem rigid1_complete (hσ : Coherent σ) (f : A → C) {n : Nat} {x : AL} {a : A}
    (ha : Semantics.sem σ x = .value a) (hn : FuelNeed.need σ x ≤ n) :
    Semantics.sem σ (rigid1 f n x : CL) = .value (f a) := by
  unfold rigid1
  rw [KnownLaws.known_complete hσ ha hn, EmbedLaws.sem_embed]

theorem rigid2_complete (hσ : Coherent σ) (f : A → B → C) {n : Nat} {x : AL} {y : BL}
    {a : A} {b : B} (ha : Semantics.sem σ x = .value a) (hb : Semantics.sem σ y = .value b)
    (hnx : FuelNeed.need σ x ≤ n) (hny : FuelNeed.need σ y ≤ n) :
    Semantics.sem σ (rigid2 f n x y : CL) = .value (f a b) := by
  unfold rigid2
  rw [KnownLaws.known_complete hσ ha hnx, KnownLaws.known_complete hσ hb hny,
    EmbedLaws.sem_embed]

theorem rigidDec_complete (hσ : Coherent σ) {p : A → Prop} [DecidablePred p]
    (f : (a : A) → p a → C) {n : Nat} {x : AL} {a : A}
    (ha : Semantics.sem σ x = .value a) (hn : FuelNeed.need σ x ≤ n) :
    Semantics.sem σ (rigidDec f n x : CL) =
      if hp : p a then .value (f a hp) else .fail := by
  unfold rigidDec
  rw [KnownLaws.known_complete hσ ha hn]
  by_cases hp : p a
  · rw [dite_eq_left hp, dite_eq_left hp, EmbedLaws.sem_embed]
  · rw [dite_eq_right hp, dite_eq_right hp, SemTarget.sem_fail]

theorem rigidDec2_complete (hσ : Coherent σ) {p : A → B → Prop} [∀ a b, Decidable (p a b)]
    (f : (a : A) → (b : B) → p a b → C) {n : Nat} {x : AL} {y : BL} {a : A} {b : B}
    (ha : Semantics.sem σ x = .value a) (hb : Semantics.sem σ y = .value b)
    (hnx : FuelNeed.need σ x ≤ n) (hny : FuelNeed.need σ y ≤ n) :
    Semantics.sem σ (rigidDec2 f n x y : CL) =
      if hp : p a b then .value (f a b hp) else .fail := by
  unfold rigidDec2
  rw [KnownLaws.known_complete hσ ha hnx, KnownLaws.known_complete hσ hb hny]
  by_cases hp : p a b
  · rw [dite_eq_left hp, dite_eq_left hp, EmbedLaws.sem_embed]
  · rw [dite_eq_right hp, dite_eq_right hp, SemTarget.sem_fail]

/-! ### A6: subset of tier 1, general form

The answers of a rigid lift are answers of any tier 1 lift `g` of the same function that
is complete under valuations: whenever the argument has value `a` under `σ`, some fuel
gives `f a`. This hypothesis is D22's adequacy, stated under valuations; it is not proved
here for tier 1 lifts in general (they are generated per function). -/

theorem rigid1_subset (hσ : Coherent σ) (f : A → C) (g : Nat → AL → CL)
    (hg : ∀ (x : AL) (a : A), Semantics.sem σ x = .value a →
      ∃ m, Semantics.sem σ (g m x) = .value (f a))
    {n : Nat} {x : AL} {v : C} (h : Semantics.sem σ (rigid1 f n x : CL) = .value v) :
    ∃ m, Semantics.sem σ (g m x) = .value v := by
  obtain ⟨a, ha, rfl⟩ := rigid1_sound hσ f h
  exact hg x a ha

end Sound

end Theorems

/-! ### A6 for `ignore` -/

/-- A6 for `ignore`: every answer of the rigid lift of `fun _ => 1` is one of `ignore.L`,
at the same fuel and valuation. -/
theorem ignore_subset {AL A : Type} [NonDet AL] [Known AL A] [Embed A AL] [ApproxOrder AL]
    [Semantics AL A] [ScopeShape AL] [FuelNeed AL] [KnownLaws AL A] {σ : Valuation}
    (hσ : Coherent σ) {n : Nat} {x : AL} {v : Nat}
    (h : Semantics.sem σ (rigid1 (fun _ : A => 1) n x : N.L) = .value v) :
    Semantics.sem σ (ignore.L n x) = .value v := by
  obtain ⟨_, _, rfl⟩ := rigid1_sound hσ _ h
  rfl

/-! ### A6 for `first` -/

namespace List.L

variable {R β : Type} [NonDet R] [Semantics R β] [SemTarget R β]

/-- A value of `known` on a list comes from some value of the continuation. -/
theorem knownG_weak {σ : Valuation} (hσ : Coherent σ) {n : Nat}
    {k : List.L N.L → (List Nat → R) → R}
    (hk : ∀ t (κ : List Nat → R) (v : β), Semantics.sem σ (k t κ) = .value v →
      ∃ l, Semantics.sem σ (κ l) = .value v) :
    ∀ (x : List.L N.L) {κ : List Nat → R} {v : β},
      Semantics.sem σ (knownG n k x κ) = .value v → ∃ l, Semantics.sem σ (κ l) = .value v
  | .nil, _, _, h => ⟨[], h⟩
  | .cons _ t, _, _, h => by
    obtain ⟨a, _, h⟩ := KnownLaws.known_sound hσ h
    obtain ⟨l, h⟩ := knownG_weak hσ hk t h
    exact ⟨a :: l, h⟩
  | .choice _ _ alts, _, _, h => by
    obtain ⟨q, _, h⟩ := sem_choice_value h
    exact knownG_weak hσ hk (alts q) h
  | .fail, _, _, h => absurd h sem_fail_ne
  | .hole _, _, _, h => by
    obtain ⟨q, _, h⟩ := sem_choice_value h
    match q, h with
    | 0, h => exact hk _ _ _ h
    | 1, h => exact hk _ _ _ h
    | _ + 2, h => exact absurd h sem_fail_ne
  | .guard _ _ x, _, _, h => by
    obtain ⟨_, h⟩ := sem_guard_value h
    exact knownG_weak hσ hk x h
  | .cut, _, _, h => absurd h sem_cut_ne

theorem known_weak {σ : Valuation} (hσ : Coherent σ) :
    ∀ {n : Nat} (x : List.L N.L) {κ : List Nat → R} {v : β},
      Semantics.sem σ (known n x κ) = .value v → ∃ l, Semantics.sem σ (κ l) = .value v
  | 0, x, _, _, h => knownG_weak hσ (fun _ _ _ h => absurd h sem_cut_ne) x h
  | n + 1, x, _, _, h => knownG_weak hσ (fun t _ _ h => known_weak hσ (n := n) t h) x h

end List.L

/-- The continuation of the rigid `head`. -/
def headK (l : List Nat) : N.L :=
  if h : l ≠ [] then embed (l.head h) else NonDet.fail

theorem first_subsetG {σ : Valuation} (hσ : Coherent σ) {n : Nat}
    {k : List.L N.L → (List Nat → N.L) → N.L} {k₁ : List.L N.L → N.L}
    (hk : ∀ t (v : Nat), Semantics.sem σ (k t headK) = .value v →
      Semantics.sem σ (k₁ t) = .value v)
    (hkw : ∀ t (κ : List Nat → N.L) (v : Nat), Semantics.sem σ (k t κ) = .value v →
      ∃ l, Semantics.sem σ (κ l) = .value v) :
    ∀ (xs : List.L N.L) {v : Nat}, Semantics.sem σ (List.L.knownG n k xs headK) = .value v →
      Semantics.sem σ (first.G k₁ xs) = .value v
  | .nil, _, h => absurd h sem_fail_ne
  | .cons x t, v, h => by
    obtain ⟨a, ha, h⟩ := KnownLaws.known_sound hσ h
    obtain ⟨l, h⟩ := List.L.knownG_weak hσ hkw t h
    have : (headK (a :: l)) = embed a := dite_eq_left (List.cons_ne_nil a l)
    rw [this, EmbedLaws.sem_embed] at h
    cases h
    exact ha
  | .choice i ars alts, v, h => by
    obtain ⟨q, hq, h⟩ := sem_choice_value h
    show Semantics.sem σ (NonDet.choice i ars _) = _
    rw [SemTarget.sem_choice, hq]
    exact first_subsetG hσ hk hkw (alts q) h
  | .fail, _, h => absurd h sem_fail_ne
  | .hole i, v, h => by
    obtain ⟨q, hq, h⟩ := sem_choice_value h
    show Semantics.sem σ (NonDet.choice i _ _) = _
    rw [SemTarget.sem_choice, hq]
    match q, h with
    | 0, h => exact hk _ _ h
    | 1, h => exact hk _ _ h
    | _ + 2, h => exact absurd h sem_fail_ne
  | .guard g c x, v, h => by
    obtain ⟨hc, h⟩ := sem_guard_value h
    show Semantics.sem σ (NonDet.guard g c _) = _
    rw [SemTarget.sem_guard, Constraint.gate_eq_of_holds hc]
    exact first_subsetG hσ hk hkw x h
  | .cut, _, h => absurd h sem_cut_ne

/-- A6 for `first`: every answer of the rigid lift of `head` (with its precondition
`xs ≠ []`) is one of `first.L`, at the same fuel and valuation. -/
theorem first_subset {σ : Valuation} (hσ : Coherent σ) :
    ∀ {n : Nat} {xs : List.L N.L} {v : Nat},
      Semantics.sem σ
        (rigidDec (fun (l : List Nat) (h : l ≠ []) => l.head h) n xs : N.L) = .value v →
      Semantics.sem σ (first.L n xs) = .value v
  | 0, xs, _, h =>
    first_subsetG hσ (fun _ _ h => absurd h sem_cut_ne) (fun _ _ _ h => absurd h sem_cut_ne)
      xs h
  | n + 1, xs, _, h =>
    first_subsetG hσ (fun _ _ h => first_subset hσ (n := n) h)
      (fun t _ _ h => List.L.known_weak hσ (n := n) t h) xs h

/-! ## The theorems at the required types

The brief requires A1–A5 for `rigid1` and `rigid2` at `N.L` and `Bool.L` arguments and
results. The generic theorems apply directly; these instances check that, with the
predicates and `sem` of the existing modules. -/

section Required

variable {σ : Valuation} {Γ : Scope} {n m : Nat}

example (f : Nat → Bool) (a : Nat) : (rigid1 f n (N.L.ofNat a) : Bool.L) = Bool.L.ofBool (f a) :=
  rigid1_embed f n a

example (f : Bool → Nat → Nat) (a : Bool) (b : Nat) :
    (rigid2 f n (Bool.L.ofBool a) (N.L.ofNat b) : N.L) = N.L.ofNat (f a b) :=
  rigid2_embed f n a b

example (f : Nat → Nat) {x x' : N.L} (h : n ≤ m) (hx : x ⊑ x') :
    (rigid1 f n x : N.L) ⊑ rigid1 f m x' := rigid1_mono f h hx

example (f : Nat → Bool → Bool) {x x' : N.L} {y y' : Bool.L} (h : n ≤ m) (hx : x ⊑ x')
    (hy : y ⊑ᵇ y') : (rigid2 f n x y : Bool.L) ⊑ᵇ rigid2 f m x' y' := rigid2_mono f h hx hy

example (f : Nat → Nat) {x : N.L} (hx : N.L.Good Γ x) : N.L.Good Γ (rigid1 f n x : N.L) :=
  rigid1_good f n hx

example (f : Bool → Nat → Bool) {x : Bool.L} {y : N.L} (hx : Bool.L.Good Γ x)
    (hy : N.L.Good Γ y) : Bool.L.Good Γ (rigid2 f n x y : Bool.L) :=
  rigid2_good f n hx hy

example (f : Nat → Nat → Nat) {x y : N.L} (hx : N.L.Scoped Γ x) (hy : N.L.Scoped Γ y) :
    N.L.Scoped Γ (rigid2 f n x y : N.L) :=
  rigid2_scoped f n hx hy

example (hσ : Coherent σ) (f : Nat → Nat → Bool) {x y : N.L} {v : Bool}
    (h : Bool.L.sem σ (rigid2 f n x y : Bool.L) = .value v) :
    ∃ a b, N.L.sem σ x = .value a ∧ N.L.sem σ y = .value b ∧ v = f a b :=
  rigid2_sound hσ f h

/-- A5 at `N.L`, with the fuel the brief states: an `N.L` hole valued `a` needs `a + 1`. -/
example (hσ : Coherent σ) (f : Nat → Nat) {i : ID} {a : Nat}
    (ha : N.L.decode (σ i) = some a) (hn : a + 1 ≤ n) :
    N.L.sem σ (rigid1 f n (N.L.hole i) : N.L) = .value (f a) :=
  rigid1_complete hσ f (show N.L.sem σ (.hole i) = .value a by simp [N.L.sem, ha, Sem.ofOption])
    (show N.L.need σ (.hole i) ≤ n by simp [N.L.need, ha]; exact hn)

/-- A5 at `Bool.L`: a `Bool.L` hole needs fuel 1. -/
example (hσ : Coherent σ) (f : Bool → Bool → Nat) {i : ID} {y : Bool.L} {a b : Bool}
    (ha : Bool.L.sem σ (.hole i) = .value a) (hb : Bool.L.sem σ y = .value b)
    (hy : Bool.L.need σ y ≤ 1) :
    N.L.sem σ (rigid2 f 1 (Bool.L.hole i) y : N.L) = .value (f a b) :=
  rigid2_complete hσ f ha hb (Nat.le_refl 1) hy

end Required

end KicsLean
