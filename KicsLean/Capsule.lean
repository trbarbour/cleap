import KicsLean.MonoSem
import KicsLean.SearchSound
theorem CleapLibraryModule.KicsLean.Capsule.runtime : True := trivial

/-!
# Capsules: encapsulated search (steps C2a, C2c)

doc/TASK-C2.md; doc/TASK-C2c.md; doc/REVIEW-D23-25.md (accepted by Tim, 16 December 2026);
doc/REVIEW-55-61.md; doc/DESIGN.md D24, D33.

A **capsule** is the result of an inner search, observed as a collection. This slice covers closed
inner queries (a `Refining` program with no outer links) and set-level observations.

* **`MemSet β`** (step C2c, M1) is a quotient of lists by having the same members. Its
  eliminators are defined by `Quotient.lift`, so the kernel checks that none of them can observe
  order or multiplicity: `[0]` and `[0, 0]` are equal (`MemSet.ofList_dup`). It exposes `isEmpty`,
  `member`, `any`, `all` and the proposition `Mem`. Step C2a used the permutation quotient here
  (`Bag`), and any function that respects permutation, such as `length`, descended to it
  (doc/REVIEW-55-61.md); the permutation quotient is now only the carrier of `CountedBag`.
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

/-! ## Membership sets (step C2c, M1) -/

/-- Two lists with the same members. -/
def SameMembers {β : Type} (l₁ l₂ : List β) : Prop := ∀ x, x ∈ l₁ ↔ x ∈ l₂

/-- Lists up to having the same members: neither order nor multiplicity is part of the class. -/
def sameMembersSetoid (β : Type) : Setoid (List β) :=
  ⟨SameMembers, ⟨fun _ _ => Iff.rfl, fun h x => (h x).symm, fun h h' x => (h x).trans (h' x)⟩⟩

/-- **A finite set of values, as a capsule observes it** (DESIGN D24, D33; TASK-C2c M1): a list
up to having the same members. `[0]` and `[0, 0]` are the same set (`MemSet.ofList_dup`), so no
function on `MemSet`, however it is defined, can tell them apart (`MemSet.observe_dup`): the
kernel checks that every eliminator respects membership. Multiplicity is observable only
through `CountedBag` (`KicsLean/CapsuleCount.lean`), behind the count gate. -/
def MemSet (β : Type) : Type := Quotient (sameMembersSetoid β)

namespace MemSet

variable {β : Type}

def ofList (l : List β) : MemSet β := Quotient.mk (sameMembersSetoid β) l

/-- Membership. -/
def Mem (v : β) (S : MemSet β) : Prop :=
  Quotient.lift (s := sameMembersSetoid β) (fun l => v ∈ l) (fun _ _ (h : SameMembers _ _) => propext (h v)) S

theorem any_congr (p : β → Bool) {l₁ l₂ : List β} (h : SameMembers l₁ l₂) :
    l₁.any p = l₂.any p := by
  apply Bool.eq_iff_iff.mpr
  rw [List.any_eq_true, List.any_eq_true]
  exact ⟨fun ⟨x, hx, hp⟩ => ⟨x, (h x).1 hx, hp⟩, fun ⟨x, hx, hp⟩ => ⟨x, (h x).2 hx, hp⟩⟩

theorem all_congr (p : β → Bool) {l₁ l₂ : List β} (h : SameMembers l₁ l₂) :
    l₁.all p = l₂.all p := by
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, List.all_eq_true]
  exact ⟨fun h' x hx => h' x ((h x).2 hx), fun h' x hx => h' x ((h x).1 hx)⟩

/-- **Existential test**: whether some member satisfies `p`. -/
def any (p : β → Bool) (S : MemSet β) : Bool :=
  Quotient.lift (s := sameMembersSetoid β) (fun l : List β => l.any p) (fun _ _ (h : SameMembers _ _) => any_congr p h) S

/-- **Universal test**: whether every member satisfies `p`. -/
def all (p : β → Bool) (S : MemSet β) : Bool :=
  Quotient.lift (s := sameMembersSetoid β) (fun l : List β => l.all p) (fun _ _ (h : SameMembers _ _) => all_congr p h) S

/-- Emptiness. -/
def isEmpty (S : MemSet β) : Bool := !S.any fun _ => true

/-- Membership test. -/
def member [DecidableEq β] (v : β) (S : MemSet β) : Bool := S.any (· == v)

theorem mem_ofList (v : β) (l : List β) : Mem v (ofList l) ↔ v ∈ l := Iff.rfl

theorem any_ofList (p : β → Bool) (l : List β) : (ofList l).any p = l.any p := rfl

theorem all_ofList (p : β → Bool) (l : List β) : (ofList l).all p = l.all p := rfl

theorem any_iff (p : β → Bool) (S : MemSet β) : S.any p = true ↔ ∃ v, Mem v S ∧ p v = true := by
  induction S using Quotient.ind with
  | _ l =>
    show l.any p = true ↔ ∃ v, v ∈ l ∧ p v = true
    rw [List.any_eq_true]

theorem all_iff (p : β → Bool) (S : MemSet β) : S.all p = true ↔ ∀ v, Mem v S → p v = true := by
  induction S using Quotient.ind with
  | _ l =>
    show l.all p = true ↔ ∀ v, v ∈ l → p v = true
    rw [List.all_eq_true]

theorem member_iff [DecidableEq β] (v : β) (S : MemSet β) : S.member v = true ↔ Mem v S := by
  unfold member
  rw [any_iff]
  constructor
  · rintro ⟨x, hx, he⟩
    rw [beq_iff_eq] at he
    subst he; exact hx
  · intro h; exact ⟨v, h, beq_self_eq_true v⟩

theorem isEmpty_iff (S : MemSet β) : S.isEmpty = true ↔ ∀ v, ¬ Mem v S := by
  unfold isEmpty
  rw [Bool.not_eq_true', ← Bool.not_eq_true, any_iff]
  constructor
  · intro h v hv; exact h ⟨v, hv, rfl⟩
  · rintro h ⟨v, hv, _⟩; exact h v hv

theorem isEmpty_ofList (l : List β) : (ofList l).isEmpty = l.isEmpty := by
  cases l <;> rfl

/-- **Q1: equality is having the same members.** -/
theorem ofList_eq_iff {l₁ l₂ : List β} : ofList l₁ = ofList l₂ ↔ SameMembers l₁ l₂ :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- Two sets with the same members are equal (extensionality). -/
theorem ext {S T : MemSet β} (h : ∀ v, Mem v S ↔ Mem v T) : S = T := by
  induction S using Quotient.ind with
  | _ l₁ => induction T using Quotient.ind with
    | _ l₂ => exact Quotient.sound h

/-- Permuted lists give the same set. -/
theorem ofList_perm {l₁ l₂ : List β} (h : List.Perm l₁ l₂) : ofList l₁ = ofList l₂ :=
  Quotient.sound fun _ => h.mem_iff

/-- **Q1: a duplicate is invisible**: `[a]` and `[a, a]` are the same set. -/
theorem ofList_dup (a : β) : ofList [a] = ofList [a, a] :=
  Quotient.sound fun _ => by
    constructor
    · intro h; exact List.mem_cons_of_mem a h
    · intro h
      rcases List.mem_cons.mp h with h | h
      · exact h ▸ List.mem_singleton_self a
      · exact h

/-- Q1 at the brief's example: `{0} = {0, 0}`. -/
theorem ofList_zero_dup : ofList [0] = ofList [0, 0] := ofList_dup 0

/-- **No observation of a `MemSet` sees multiplicity**: any function at all, into any type, gives
the same result on `[a]` and `[a, a]`. -/
theorem observe_dup {γ : Sort _} (f : MemSet β → γ) (a : β) : f (ofList [a]) = f (ofList [a, a]) :=
  congrArg f (ofList_dup a)

end MemSet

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

/-- **A capsule**: undecided, or a decided set of values (TASK-C2c M1: a set, not a bag). -/
inductive Capsule (β : Type) where
  | undecided
  | decided (s : MemSet β)

/-- Read every answer; `none` if one is not ground. -/
def readAll {α β : Type} [Semantics α β] [GroundRead α β] : List (Answer α) → Option (List β)
  | [] => some []
  | a :: as => match GroundRead.read a.value, readAll as with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- **The ground answers of an exhaustive run**, one per reported answer, in search order;
`none` unless the run is exhaustive and every answer is ground. This is the search's own
output (as `P.search` is), not a capsule observation: D33's restriction is on the capsule
interface, which exposes it as a set (`capsule`), or as a bag behind the count gate
(`capsuleCounted`, TASK-C2c M2). Lean code that holds `P` can always count its answers. -/
def groundAnswers {α β : Type} [Normalize α] [ApproxOrder α] [Semantics α β] [GroundRead α β]
    (P : Refining α) (k : Nat) (budget : Nat := defaultBudget) : Option (List β) :=
  let r := P.search k budget
  if r.flags.exhaustive then readAll r.answers else none

/-- **The capsule of a closed inner query**: decided only at an exhaustive run with ground
answers, and then the set of their values. -/
def capsule {α β : Type} [Normalize α] [ApproxOrder α] [Semantics α β] [GroundRead α β]
    (P : Refining α) (k : Nat) (budget : Nat := defaultBudget) : Capsule β :=
  match groundAnswers P k budget with
  | some vs => .decided (MemSet.ofList vs)
  | none => .undecided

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

theorem groundAnswers_some {P : Refining α} {k budget : Nat} {vs : List β}
    (h : groundAnswers P k budget = some vs) :
    (P.search k budget).flags.exhaustive = true ∧ readAll (P.search k budget).answers = some vs := by
  simp only [groundAnswers] at h
  split at h
  · rename_i hex; exact ⟨hex, h⟩
  · cases h

theorem capsule_decided {P : Refining α} {k budget : Nat} {B : MemSet β}
    (h : capsule P k budget = .decided B) :
    (P.search k budget).flags.exhaustive = true ∧
      ∃ vs, readAll (P.search k budget).answers = some vs ∧ B = MemSet.ofList vs := by
  unfold capsule at h
  split at h
  · rename_i vs hvs
    cases h
    obtain ⟨hex, hr⟩ := groundAnswers_some hvs
    exact ⟨hex, vs, hr, rfl⟩
  · cases h

/-- **A run that is not exhaustive gives an undecided capsule.** -/
theorem capsule_undecided_of_not_exhaustive (P : Refining α) (k budget : Nat)
    (h : (P.search k budget).flags.exhaustive = false) : capsule (β := β) P k budget = .undecided := by
  simp only [capsule, groundAnswers, h]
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
    capsule P k budget = .decided (MemSet.ofList vs) := by
  simp only [capsule, groundAnswers, hex, hr]
  rfl

/-- An undecided capsule from a non-ground answer (for tests). -/
theorem capsule_of_none {P : Refining α} {k budget : Nat}
    (hr : readAll (β := β) (P.search k budget).answers = none) :
    capsule (β := β) P k budget = .undecided := by
  have hg : groundAnswers (β := β) P k budget = none := by
    simp only [groundAnswers, hr]
    split <;> rfl
  simp only [capsule, hg]

variable [Agrees α β] [Completes α β] [LawfulProbe α]

/-- **Membership in a decided capsule is the program's denotation**, for a good refining program
whose values survive refinement. -/
theorem capsule_mem_iff [MonoSem α β] (P : Refining α)
    (hG : ∀ n, Completes.Good (P.run n Supply.root)) {k budget : Nat} {B : MemSet β}
    (h : capsule P k budget = .decided B) (v : β) : B.Mem v ↔ answersRaw P.run v := by
  obtain ⟨hex, vs, hvs, rfl⟩ := capsule_decided h
  rw [MemSet.mem_ofList]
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
    (hG : ∀ n, Completes.Good (P.run n Supply.root)) {k budget : Nat} {B : MemSet β}
    (h : capsule P k budget = .decided B) : B.isEmpty = true ↔ ∀ v, ¬ answersRaw P.run v := by
  rw [MemSet.isEmpty_iff]
  exact ⟨fun h' v hv => h' v ((capsule_mem_iff P hG h v).mpr hv),
    fun h' v hv => h' v ((capsule_mem_iff P hG h v).mp hv)⟩

/-- **Decided capsules agree**: at any two fuels and budgets, a program's decided capsules have the
same members. Stability for the actual schedule, at the level of sets. -/
theorem capsule_decided_agree [MonoSem α β] (P : Refining α)
    (hG : ∀ n, Completes.Good (P.run n Supply.root)) {k k' budget budget' : Nat} {B B' : MemSet β}
    (h : capsule P k budget = .decided B) (h' : capsule P k' budget' = .decided B') (v : β) :
    B.Mem v ↔ B'.Mem v :=
  (capsule_mem_iff P hG h v).trans (capsule_mem_iff P hG h' v).symm

/-- **Decided capsules are equal** (C2c): a set is determined by its members, so two decided
capsules of a program are the same set, whatever their fuel and budget. Under C2a's bags this
held only up to members. -/
theorem capsule_decided_eq [MonoSem α β] (P : Refining α)
    (hG : ∀ n, Completes.Good (P.run n Supply.root)) {k k' budget budget' : Nat} {B B' : MemSet β}
    (h : capsule P k budget = .decided B) (h' : capsule P k' budget' = .decided B') : B = B' :=
  MemSet.ext (capsule_decided_agree P hG h h')

end Laws

/-! ## Axioms (pinned) -/

/-- info: 'KicsLean.capsule_mem_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms capsule_mem_iff
/-- info: 'KicsLean.capsule_isEmpty_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms capsule_isEmpty_iff
/-- info: 'KicsLean.capsule_decided_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms capsule_decided_agree
/-- info: 'KicsLean.capsule_decided_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms capsule_decided_eq
/-- info: 'KicsLean.MemSet.ofList_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MemSet.ofList_eq_iff
/-- info: 'KicsLean.MemSet.observe_dup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms MemSet.observe_dup
/-- info: 'KicsLean.capsule' does not depend on any axioms -/
#guard_msgs in #print axioms capsule

end KicsLean
