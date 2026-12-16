import KicsLean.MonoSem
import KicsLean.SearchSound

/-!
# Capsules: encapsulated search, first slice (step C2a)

doc/TASK-C2.md; doc/REVIEW-D23-25.md (accepted by Tim, 16 December 2026); doc/DESIGN.md D24, D33.

A **capsule** is the result of an inner search, observed as a collection. This slice covers closed
inner queries (a `Refining` program with no outer links) and set-level observations.

* **`Bag β`** is a quotient of lists by permutation (`List.Perm`). Its eliminators are defined by
  `Quotient.lift`, so the kernel checks that none of them can observe order (review questions 1
  and 3). This slice exposes `isEmpty`, `member`, `any`, `all` and the proposition `Mem`; counts
  and folds come in C2b, behind a check that the inner computation has no free variables.
* **`Capsule β`** is `undecided` or `decided B`. A capsule is decided only when the inner search
  reports exhaustive (no narrowing cut, no budget cut, nothing undecided) and every reported
  answer is ground (`GroundRead`); otherwise it is undecided, never an incomplete collection
  (review questions 4–6).

Theorems: membership in a decided capsule is exactly the program's denotation
(`capsule_mem_iff`); emptiness is absence (`capsule_isEmpty_iff`); two decided capsules of the
same program agree, whatever their fuel and budget (`capsule_decided_agree`); a run that is not
exhaustive is undecided (`capsule_undecided_of_not_exhaustive`).
-/

namespace KicsLean

/-! ## Bags -/

/-- Lists up to permutation. -/
def permSetoid (β : Type) : Setoid (List β) :=
  ⟨List.Perm, ⟨List.Perm.refl, List.Perm.symm, List.Perm.trans⟩⟩

/-- **A finite bag**: a list up to permutation. No equality test, no `Repr`, no way to read the
order back. -/
def Bag (β : Type) : Type := Quotient (permSetoid β)

namespace Bag

variable {β : Type}

def ofList (l : List β) : Bag β := Quotient.mk (permSetoid β) l

/-- Membership. -/
def Mem (v : β) (B : Bag β) : Prop :=
  Quotient.lift (fun l => v ∈ l) (fun _ _ h => propext (List.Perm.mem_iff h)) B

def isEmpty (B : Bag β) : Bool :=
  Quotient.lift (fun l : List β => l.isEmpty)
    (fun l₁ l₂ h => by
      have := List.Perm.length_eq h
      cases l₁ <;> cases l₂ <;> first | rfl | cases this) B

theorem perm_any (p : β → Bool) {l₁ l₂ : List β} (h : List.Perm l₁ l₂) : l₁.any p = l₂.any p := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.any_cons, ih]
  | swap x y l => simp only [List.any_cons, ← Bool.or_assoc, Bool.or_comm (p y) (p x)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem perm_all (p : β → Bool) {l₁ l₂ : List β} (h : List.Perm l₁ l₂) : l₁.all p = l₂.all p := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.all_cons, ih]
  | swap x y l => simp only [List.all_cons, ← Bool.and_assoc, Bool.and_comm (p y) (p x)]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Whether some element satisfies `p`. -/
def any (p : β → Bool) (B : Bag β) : Bool :=
  Quotient.lift (fun l : List β => l.any p) (fun _ _ h => perm_any p h) B

def all (p : β → Bool) (B : Bag β) : Bool :=
  Quotient.lift (fun l : List β => l.all p) (fun _ _ h => perm_all p h) B

def member [DecidableEq β] (v : β) (B : Bag β) : Bool := B.any (· == v)

theorem mem_ofList (v : β) (l : List β) : Mem v (ofList l) ↔ v ∈ l := Iff.rfl

theorem isEmpty_ofList (l : List β) : (ofList l).isEmpty = l.isEmpty := rfl

theorem member_iff [DecidableEq β] (v : β) (B : Bag β) : B.member v = true ↔ Mem v B := by
  induction B using Quotient.ind with
  | _ l =>
    show l.any (· == v) = true ↔ v ∈ l
    rw [List.any_eq_true]
    constructor
    · rintro ⟨x, hx, he⟩
      rw [beq_iff_eq] at he
      subst he; exact hx
    · intro h; exact ⟨v, h, beq_self_eq_true v⟩

theorem isEmpty_iff (B : Bag β) : B.isEmpty = true ↔ ∀ v, ¬ Mem v B := by
  induction B using Quotient.ind with
  | _ l =>
    show l.isEmpty = true ↔ ∀ v, ¬ v ∈ l
    cases l with
    | nil => exact ⟨fun _ v h => (nomatch h), fun _ => rfl⟩
    | cons x l => exact ⟨fun h => (nomatch h), fun h => absurd List.mem_cons_self (h x)⟩

/-- Permuted lists give the same bag. -/
theorem ofList_perm {l₁ l₂ : List β} (h : List.Perm l₁ l₂) : ofList l₁ = ofList l₂ :=
  Quotient.sound h

end Bag

/-! ## Ground answers -/

/-- Reading a ground answer: `read a = some v` means that every valuation gives `a` the value
`v`. Instances read hole-free normal forms. -/
class GroundRead (α : Type) (β : outParam Type) [Semantics α β] where
  read : α → Option β
  sound : ∀ {a : α} {v : β}, read a = some v → ∀ σ, Instance σ a v

theorem N.L.sem_toNat (σ : Valuation) : ∀ {t : N.L} {v : Nat}, t.toNat? = some v →
    N.L.sem σ t = .value v
  | .zero, v, h => by cases h; rfl
  | .succ t, v, h => by
    simp only [N.L.toNat?] at h
    cases ht : t.toNat? with
    | none => rw [ht] at h; cases h
    | some w =>
      rw [ht] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      show (N.L.sem σ t).map (· + 1) = _
      rw [N.L.sem_toNat σ ht]; rfl
  | .choice .., _, h | .fail, _, h | .hole _, _, h | .guard .., _, h | .cut, _, h => by cases h

instance : GroundRead N.L Nat := ⟨N.L.toNat?, fun h σ => N.L.sem_toNat σ h⟩

/-! ## Capsules -/

/-- **A capsule**: undecided, or a decided bag of values. -/
inductive Capsule (β : Type) where
  | undecided
  | decided (b : Bag β)

/-- Read every answer; `none` if one is not ground. -/
def readAll {α β : Type} [Semantics α β] [GroundRead α β] : List (Answer α) → Option (List β)
  | [] => some []
  | a :: as => match GroundRead.read a.value, readAll as with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- **The capsule of a closed inner query**: decided only at an exhaustive run with ground answers. -/
def capsule {α β : Type} [Normalize α] [ApproxOrder α] [Semantics α β] [GroundRead α β]
    (P : Refining α) (k : Nat) (budget : Nat := defaultBudget) : Capsule β :=
  let r := P.search k budget
  if r.flags.exhaustive then
    match readAll r.answers with
    | some vs => .decided (Bag.ofList vs)
    | none => .undecided
  else .undecided

section Read

variable {α β : Type} [Semantics α β] [GroundRead α β]

theorem readAll_mem : ∀ {as : List (Answer α)} {vs : List β}, readAll as = some vs →
    ∀ v ∈ vs, ∃ a ∈ as, GroundRead.read a.value = some v
  | [], vs, h, v, hv => by
    simp only [readAll, Option.some.injEq] at h; subst h; cases hv
  | a :: as, vs, h, v, hv => by
    simp only [readAll] at h
    split at h
    · rename_i w ws hw hws
      simp only [Option.some.injEq] at h
      subst h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact ⟨a, List.mem_cons_self, hw⟩
      · obtain ⟨b, hb, hr⟩ := readAll_mem hws v hv
        exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩
    · cases h

theorem readAll_all : ∀ {as : List (Answer α)} {vs : List β}, readAll as = some vs →
    ∀ a ∈ as, ∃ v ∈ vs, GroundRead.read a.value = some v
  | [], _, _, a, ha => by cases ha
  | b :: as, vs, h, a, ha => by
    simp only [readAll] at h
    split at h
    · rename_i w ws hw hws
      simp only [Option.some.injEq] at h
      subst h
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨w, List.mem_cons_self, hw⟩
      · obtain ⟨v, hv, hr⟩ := readAll_all hws a ha
        exact ⟨v, List.mem_cons_of_mem _ hv, hr⟩
    · cases h

end Read

section Laws

variable {α β : Type} [Normalize α] [Semantics α β] [ApproxOrder α] [GroundRead α β]

theorem capsule_decided {P : Refining α} {k budget : Nat} {B : Bag β}
    (h : capsule P k budget = .decided B) :
    (P.search k budget).flags.exhaustive = true ∧
      ∃ vs, readAll (P.search k budget).answers = some vs ∧ B = Bag.ofList vs := by
  simp only [capsule] at h
  split at h
  · rename_i hex
    split at h
    · rename_i vs hvs
      cases h
      exact ⟨hex, vs, hvs, rfl⟩
    · cases h
  · cases h

/-- **A run that is not exhaustive gives an undecided capsule.** -/
theorem capsule_undecided_of_not_exhaustive (P : Refining α) (k budget : Nat)
    (h : (P.search k budget).flags.exhaustive = false) : capsule (β := β) P k budget = .undecided := by
  simp only [capsule, h]
  rfl

omit [ApproxOrder α] [GroundRead α β] in
theorem searchRounds_flags (stop : Bool) (P : Program α) (budget : Nat) :
    ∀ (ns : List Nat) (acc : SearchResult α), ns ≠ [] →
      ∃ n ∈ ns, (searchRounds stop P budget ns acc).flags = (searchAt P n budget).flags
  | [], _, h => absurd rfl h
  | n :: ns, acc, _ => by
    simp only [searchRounds]
    split
    · exact ⟨n, List.mem_cons_self, rfl⟩
    · cases ns with
      | nil => exact ⟨n, List.mem_cons_self, rfl⟩
      | cons n' ns' =>
        obtain ⟨m, hm, hf⟩ := searchRounds_flags stop P budget (n' :: ns') _ (List.cons_ne_nil _ _)
        exact ⟨m, List.mem_cons_of_mem _ hm, hf⟩

omit [ApproxOrder α] [GroundRead α β] [Normalize α] [Semantics α β] in
theorem rounds_ne_nil (k : Nat) : rounds k ≠ [] := by
  unfold rounds
  split
  · exact List.cons_ne_nil _ _
  · simp only
    split
    · exact List.ne_nil_of_mem (List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.succ_pos _), rfl⟩)
    · exact List.ne_nil_of_mem (List.mem_append_right _ List.mem_cons_self)

/-- **An inner search that no round finishes gives an undecided capsule at every fuel.** -/
theorem capsule_undecided_of_rounds (P : Refining α) (budget : Nat)
    (h : ∀ n, (searchAt P.run n budget).flags.exhaustive = false) (k : Nat) :
    capsule (β := β) P k budget = .undecided := by
  apply capsule_undecided_of_not_exhaustive
  obtain ⟨n, _, hf⟩ := searchRounds_flags true P.run budget (rounds k) ⟨[], Flags.none, []⟩
    (rounds_ne_nil k)
  show (searchRounds true P.run budget (rounds k) ⟨[], Flags.none, []⟩).flags.exhaustive = false
  rw [hf]; exact h n

/-- A decided capsule from its computed parts (for tests). -/
theorem capsule_of {P : Refining α} {k budget : Nat} {vs : List β}
    (hex : (P.search k budget).flags.exhaustive = true)
    (hr : readAll (P.search k budget).answers = some vs) :
    capsule P k budget = .decided (Bag.ofList vs) := by
  simp only [capsule, hex, hr]
  rfl

/-- An undecided capsule from a non-ground answer (for tests). -/
theorem capsule_of_none {P : Refining α} {k budget : Nat}
    (hr : readAll (β := β) (P.search k budget).answers = none) :
    capsule (β := β) P k budget = .undecided := by
  simp only [capsule, hr]
  split <;> rfl

variable [Agrees α β] [Completes α β] [LawfulProbe α]

/-- **Membership in a decided capsule is the program's denotation**, for a good refining program
whose values survive refinement. -/
theorem capsule_mem_iff [MonoSem α β] (P : Refining α)
    (hG : ∀ n, Completes.Good (P.run n Supply.root)) {k budget : Nat} {B : Bag β}
    (h : capsule P k budget = .decided B) (v : β) : B.Mem v ↔ answers P.run v := by
  obtain ⟨hex, vs, hvs, rfl⟩ := capsule_decided h
  rw [Bag.mem_ofList]
  constructor
  · intro hv
    obtain ⟨a, ha, hr⟩ := readAll_mem hvs v hv
    have hws := Refining.search_wellScoped P hG k budget a ha
    obtain ⟨σ, hσ, hs⟩ := DecisionMap.exists_model hws
    exact Refining.search_answers P hG k budget a ha σ v hσ hs (GroundRead.sound hr σ)
  · rintro ⟨n, σ, hσ, hn⟩
    obtain ⟨n₀, _, hc⟩ := Refining.search_complete P hG k budget hex
    have hm : Semantics.sem σ (P.run (max n n₀) Supply.root) = .value v :=
      MonoSem.sem_mono σ (P.refines Supply.root (Nat.le_max_left n n₀)) hn
    obtain ⟨a, ha, _, hI⟩ := hc (max n n₀) (Nat.le_max_right n n₀) σ v hσ hm
    obtain ⟨w, hw, hr⟩ := readAll_all hvs a ha
    have hI' := GroundRead.sound hr σ
    have : Semantics.sem σ a.value = .value v := hI
    rw [hI'] at this
    cases this
    exact hw

/-- **Emptiness of a decided capsule is absence.** -/
theorem capsule_isEmpty_iff [MonoSem α β] (P : Refining α)
    (hG : ∀ n, Completes.Good (P.run n Supply.root)) {k budget : Nat} {B : Bag β}
    (h : capsule P k budget = .decided B) : B.isEmpty = true ↔ ∀ v, ¬ answers P.run v := by
  rw [Bag.isEmpty_iff]
  exact ⟨fun h' v hv => h' v ((capsule_mem_iff P hG h v).mpr hv),
    fun h' v hv => h' v ((capsule_mem_iff P hG h v).mp hv)⟩

/-- **Decided capsules agree**: at any two fuels and budgets, a program's decided capsules have the
same members. Stability for the actual schedule, at the level of sets. -/
theorem capsule_decided_agree [MonoSem α β] (P : Refining α)
    (hG : ∀ n, Completes.Good (P.run n Supply.root)) {k k' budget budget' : Nat} {B B' : Bag β}
    (h : capsule P k budget = .decided B) (h' : capsule P k' budget' = .decided B') (v : β) :
    B.Mem v ↔ B'.Mem v :=
  (capsule_mem_iff P hG h v).trans (capsule_mem_iff P hG h' v).symm

end Laws

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.capsule_mem_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms capsule_mem_iff
/-- info: 'KicsLean.capsule_isEmpty_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms capsule_isEmpty_iff
/-- info: 'KicsLean.capsule_decided_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms capsule_decided_agree
/-- info: 'KicsLean.capsule' does not depend on any axioms -/
#guard_msgs in #print axioms capsule

end KicsLean
