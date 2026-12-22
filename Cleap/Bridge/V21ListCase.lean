import Cleap.Bridge.V20Filter

/-!
# Cleap.Bridge.V21ListCase: selection and dependence for a matcher on a list (step V21.4, W8, H4)

doc/TASK-V21.md W8. V20 proved for a matcher on `Bool.L` that a path selects at most one
continuation and that the result depends on the continuations only there. This is the same for a
one-level matcher on a list: a nullary continuation for `nil`, and one for `cons` that takes the
head and the tail. A selection names the fields: `SelectsL n d π (some (h, t))` says that the
continuation for `cons` runs on `h` and `t`, so the dependence theorem (`caseListL_adequate`) lets
two continuations differ at every other argument. A narrowed hole at fuel `n + 1` selects `nil` on
alternative `0`, and on alternative `1` `cons` on the hole's own two children.

`#logic_matcher_class` (`Cleap.Bridge.V21Matcher`) generates the equations and both theorems for a
lifted matcher.
-/

namespace Cleap.Bridge.V21ListCase

open KicsLean (ID NonDet)
open Cleap.Bridge.V20Filter (ReachesD prefix_comparable)

local notation "LL" => _root_.List.L

variable {α β : Type} [NonDet α] [NonDet β]

/-- The defining equations of a generated one-level matcher on a list (`List.zipWith.M1.G`). -/
structure IsCaseListG (G : (LL α → β) → Nat → (Unit → β) → (α → LL α → β) → LL α → β) : Prop where
  nil : ∀ k n c c₁, G k n c c₁ .nil = c ()
  cons : ∀ k n c c₁ h t, G k n c c₁ (.cons h t) = c₁ h t
  choice : ∀ k n c c₁ i ars alts,
    G k n c c₁ (.choice i ars alts) = NonDet.choice i ars fun j => G k n c c₁ (alts j)
  fail : ∀ k n c c₁, G k n c c₁ .fail = NonDet.fail
  hole : ∀ k n c c₁ i, G k n c c₁ (.hole i) = _root_.List.L.narrow i k
  guard : ∀ k n c c₁ g cn x, G k n c c₁ (.guard g cn x) = NonDet.guard g cn (G k n c c₁ x)
  cut : ∀ k n c c₁, G k n c c₁ .cut = NonDet.cut

/-- The fuel levels of a generated matcher on a list (`List.zipWith.M1.L`). -/
structure IsCaseListL (M : Nat → (Unit → β) → (α → LL α → β) → LL α → β)
    (G : (LL α → β) → Nat → (Unit → β) → (α → LL α → β) → LL α → β) : Prop where
  zero : ∀ c c₁ x, M 0 c c₁ x = G (fun _ => NonDet.cut) 0 c c₁ x
  succ : ∀ n c c₁ x, M (n + 1) c c₁ x = G (fun t => M n c c₁ t) (n + 1) c c₁ x

/-- **The continuation the scrutinee selects, with its fields**: `none` for `nil`, `some (h, t)`
for `cons`, from the scrutinee alone. -/
inductive SelectsL : Nat → LL α → List Nat → Option (α × LL α) → Prop
  | nil {n : Nat} : SelectsL n .nil [] none
  | cons {n : Nat} {h : α} {t : LL α} : SelectsL n (.cons h t) [] (some (h, t))
  | alt {n : Nat} {i : ID} {ars : List Nat} {alts : Nat → LL α} {j : Nat} {π : List Nat}
      {f : Option (α × LL α)} :
      SelectsL n (alts j) π f → SelectsL n (.choice i ars alts) (j :: π) f
  | guard {n : Nat} {g : ID} {cn : KicsLean.Constraint} {x : LL α} {π : List Nat}
      {f : Option (α × LL α)} : SelectsL n x π f → SelectsL n (.guard g cn x) π f
  | holeNil {n : Nat} {i : ID} : SelectsL (n + 1) (.hole i) [0] none
  | holeCons {n : Nat} {i : ID} :
      SelectsL (n + 1) (.hole i) [1] (some (NonDet.hole (.child 0 i), NonDet.hole (.child 1 i)))

/-- **At most one continuation on a path, on one pair of fields.** -/
theorem SelectsL.unique {n : Nat} {d : LL α} {π₁ π₂ : List Nat} {f₁ f₂ : Option (α × LL α)}
    (h₁ : SelectsL n d π₁ f₁) (h₂ : SelectsL n d π₂ f₂) (hπ : π₁ <+: π₂) : π₁ = π₂ ∧ f₁ = f₂ := by
  induction h₁ generalizing π₂ f₂ with
  | nil => cases h₂; exact ⟨rfl, rfl⟩
  | cons => cases h₂; exact ⟨rfl, rfl⟩
  | alt _ ih =>
    cases h₂ with
    | alt h₂ =>
      obtain ⟨rfl, hπ'⟩ := List.cons_prefix_cons.mp hπ
      obtain ⟨e, e'⟩ := ih h₂ hπ'
      exact ⟨e ▸ rfl, e'⟩
  | guard _ ih => cases h₂ with
    | guard h₂ => exact ih h₂ hπ
  | holeNil =>
    cases h₂ with
    | holeNil => exact ⟨rfl, rfl⟩
    | holeCons => exact absurd (List.cons_prefix_cons.mp hπ).1 (by decide)
  | holeCons =>
    cases h₂ with
    | holeNil => exact absurd (List.cons_prefix_cons.mp hπ).1 (by decide)
    | holeCons => exact ⟨rfl, rfl⟩

/-- The selected continuation's result, on its fields. -/
def callOutL (c : Unit → β) (c₁ : α → LL α → β) : Option (α × LL α) → β
  | none => c ()
  | some (h, t) => c₁ h t

/-- The lower level a matcher's fuel `n` hands to a narrowed hole. -/
def lowerL (M : Nat → (Unit → β) → (α → LL α → β) → LL α → β) (c : Unit → β) (c₁ : α → LL α → β) :
    Nat → LL α → β
  | 0 => fun _ => NonDet.cut
  | n + 1 => M n c c₁

variable {M : Nat → (Unit → β) → (α → LL α → β) → LL α → β}
  {G : (LL α → β) → Nat → (Unit → β) → (α → LL α → β) → LL α → β}

omit [NonDet α] in
theorem caseListL_eq (hM : IsCaseListL M G) (n : Nat) (c : Unit → β) (c₁ : α → LL α → β)
    (x : LL α) : M n c c₁ x = G (lowerL M c c₁ n) n c c₁ x := by
  cases n
  · exact hM.zero c c₁ x
  · exact hM.succ _ c c₁ x

theorem caseListL_nil (hM : IsCaseListL M G) (hG : IsCaseListG G) (n : Nat) (c : Unit → β)
    (c₁ : α → LL α → β) : M n c c₁ .nil = c () := by
  rw [caseListL_eq hM]; exact hG.nil ..

theorem caseListL_cons (hM : IsCaseListL M G) (hG : IsCaseListG G) (n : Nat) (c : Unit → β)
    (c₁ : α → LL α → β) (h : α) (t : LL α) : M n c c₁ (.cons h t) = c₁ h t := by
  rw [caseListL_eq hM]; exact hG.cons ..

/-- **H4, selection.** On a path on which the scrutinee selects a continuation with its fields, the
matcher's result is that continuation's, on those fields. -/
theorem caseListL_selected (hM : IsCaseListL M G) (hG : IsCaseListG G) (c : Unit → β)
    (c₁ : α → LL α → β) {n : Nat} {d : LL α} {π : List Nat} {f : Option (α × LL α)}
    (h : SelectsL n d π f) : ReachesD (M n c c₁ d) π (callOutL c c₁ f) := by
  induction h with
  | nil => rw [caseListL_nil hM hG]; exact .refl _
  | cons => rw [caseListL_cons hM hG]; exact .refl _
  | alt _ ih => rw [caseListL_eq hM] at ih; rw [caseListL_eq hM, hG.choice]; exact .alt ih
  | guard _ ih => rw [caseListL_eq hM] at ih; rw [caseListL_eq hM, hG.guard]; exact .guard ih
  | @holeNil n i =>
    rw [caseListL_eq hM, hG.hole]
    exact .alt (j := 0) (show ReachesD (M n c c₁ .nil) [] _ by
      rw [caseListL_nil hM hG]; exact .refl _)
  | @holeCons n i =>
    rw [caseListL_eq hM, hG.hole]
    exact .alt (j := 1) (show ReachesD (M n c c₁ (.cons _ _)) [] _ by
      rw [caseListL_cons hM hG]; exact .refl _)

/-- **H4, dependence.** The matcher depends on its continuations only at the ones the scrutinee
selects, on the fields it selects them with. -/
theorem caseListL_adequate (hM : IsCaseListL M G) (hG : IsCaseListG G) (n : Nat) (d : LL α)
    (c c' : Unit → β) (c₁ c₁' : α → LL α → β)
    (h : ∀ π f, SelectsL n d π f → callOutL c c₁ f = callOutL c' c₁' f) :
    M n c c₁ d = M n c' c₁' d := by
  induction d with
  | nil => rw [caseListL_nil hM hG, caseListL_nil hM hG]; exact h [] none .nil
  | cons x t _ => rw [caseListL_cons hM hG, caseListL_cons hM hG]; exact h [] (some (x, t)) .cons
  | choice i ars alts ih =>
    rw [caseListL_eq hM, hG.choice, caseListL_eq hM, hG.choice]
    congr 1; funext j
    rw [← caseListL_eq hM, ← caseListL_eq hM]
    exact ih j fun π f hs => h (j :: π) f (.alt hs)
  | fail => rw [caseListL_eq hM, hG.fail, caseListL_eq hM, hG.fail]
  | hole i =>
    rw [caseListL_eq hM, hG.hole, caseListL_eq hM, hG.hole]
    cases n with
    | zero => rfl
    | succ n =>
      unfold _root_.List.L.narrow
      congr 1; funext j
      rcases j with _ | _ | j
      · show M n c c₁ .nil = M n c' c₁' .nil
        rw [caseListL_nil hM hG, caseListL_nil hM hG]; exact h [0] none .holeNil
      · show M n c c₁ (.cons _ _) = M n c' c₁' (.cons _ _)
        rw [caseListL_cons hM hG, caseListL_cons hM hG]; exact h [1] (some _) .holeCons
      · rfl
  | guard g cn x ih =>
    rw [caseListL_eq hM, hG.guard, caseListL_eq hM, hG.guard, ← caseListL_eq hM, ← caseListL_eq hM,
      ih fun π f hs => h π f (.guard hs)]
  | cut => rw [caseListL_eq hM, hG.cut, caseListL_eq hM, hG.cut]

/-- **H4 for a matcher**: its equations, selection, uniqueness and dependence. -/
structure ListCase (M : Nat → (Unit → β) → (α → LL α → β) → LL α → β) : Prop where
  equations : ∃ G, IsCaseListL M G ∧ IsCaseListG G
  selected : ∀ (c : Unit → β) (c₁ : α → LL α → β) {n : Nat} {d : LL α} {π : List Nat}
    {f : Option (α × LL α)}, SelectsL n d π f → ReachesD (M n c c₁ d) π (callOutL c c₁ f)
  unique : ∀ {n : Nat} {d : LL α} {π₁ π₂ : List Nat} {f₁ f₂ : Option (α × LL α)},
    SelectsL n d π₁ f₁ → SelectsL n d π₂ f₂ → π₁ <+: π₂ → π₁ = π₂ ∧ f₁ = f₂
  dependence : ∀ (n : Nat) (d : LL α) (c c' : Unit → β) (c₁ c₁' : α → LL α → β),
    (∀ π f, SelectsL n d π f → callOutL c c₁ f = callOutL c' c₁' f) → M n c c₁ d = M n c' c₁' d

theorem listCase_of (hM : IsCaseListL M G) (hG : IsCaseListG G) : ListCase M :=
  { equations := ⟨G, hM, hG⟩
    selected := fun c c₁ _ _ _ _ h => caseListL_selected hM hG c c₁ h
    unique := SelectsL.unique
    dependence := caseListL_adequate hM hG }

/-- The wrong fields: a matcher that hands its `cons` continuation the list itself as the tail has
no `ListCase`. The result is observed at a one-element list. -/
theorem wrong_tail_no_listCase {h : α} {b b' : β} (hb : b ≠ b')
    (hM : ∀ n c c₁ x t, M n c c₁ (.cons x t) = c₁ x (.cons x t)) : ¬ ListCase M := by
  intro H
  have e := H.dependence 0 (.cons h .nil) (fun _ => b) (fun _ => b) (fun _ _ => b)
    (fun _ t => match t with | .nil => b | _ => b') (by
      intro π f hs
      cases hs
      rfl)
  rw [hM, hM] at e
  exact hb e

end Cleap.Bridge.V21ListCase
