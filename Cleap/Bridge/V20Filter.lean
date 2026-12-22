import Cleap.Bridge.Regions
import Cleap.Bridge.V24List

/-!
# Cleap.Bridge.V20Filter: a list recursion whose recursive calls sit in a matcher's continuations (step V20.2)

doc/TASK-V20.md W5–W8, H2, H3, after Fable's ruling on V20.2 (21 December 2026). Production
refuses `List.filter.G` by G3: a function containing a recursive call is handed to the matcher
`List.filter.M1.L`, "whose calls of it are not modelled: inlining may copy it, so one occurrence
in `G.eq_def` would stand for several calls". The validator accepts it. This module proves, for
the class `List.filter` belongs to, the property G3 guards, from the defining equations alone.

* **The matcher on `Bool.L`** (`IsCaseBoolG`, `IsCaseBoolL`, as `IsCaseG`/`IsCaseL` on numbers):
  `SelectsB n d π b`, from the scrutinee alone, says that `d` on the decision path `π` selects the
  continuation `b` (`false`: the first, `true`: the second). At most one per path
  (`SelectsB.unique`); the matcher uses the selected one (`caseBoolL_selected`) and depends on its
  continuations only there (`caseBoolL_adequate`). This is H2 for `Bool.L`.
* **The class** (`IsFilterG`, `IsFilterL`): a recursion on a list with a supply whose `cons` step
  computes `d := p (site a s) h` and hands the recursive calls at `site j₁ s` and `site j₂ s`,
  under two contexts `C₁`, `C₂` that take no supply, to the two continuations of such a matcher on
  `d`; a narrowed hole continues one fuel level down at the same supply. `List.filter.G` and
  `List.filter.L` satisfy these equations with `a = 0`, `j₁ = 1`, `j₂ = 2`, `C₁ = fun _ r => r`,
  `C₂ = cons`, each field by `rfl`.
* **The invocations** (`InvokedF`): one rule per equation; a path runs through the inputs'
  decisions (the list's choices and the matcher's selection on `d`). The step at depth `k`
  receives `w ++ s`, `w` a word over `{j₁, j₂}` of length `k` (`InvokedF.supply`); on one path at
  most one invocation per depth (`InvokedF.unique`); the relation is adequate (`filter_adequate`:
  the recursion depends on `p` only at the invocations listed, with their supply and element).
* **The invariant G3 guards** (`G3Inv`): adequacy, V19's `J7` with `A = [a]` (distinct
  invocations on one path allocate in disjoint fresh regions, after rebasing), and uniqueness per
  depth. `filterClass_inv`: every recursion of the class has it, for every fuel (`0` included),
  supply, predicate and list (holes and choices included), provided `a ∉ {j₁, j₂}`.

**What this invariant doesn't say (step V21).** It is stated on the defining equations, which are read
after inlining. A body that makes two independent recursive calls at one supply has it too
(`Cleap.Bridge.V21Twin.twice_inv`), so it is no reason to lift refusal G3. The statement G3 protects
is on the occurrences before inlining: `Cleap.Bridge.V21Occ.G3Obl`, of which this invariant is one
part. The premises `filterClass_inv` consumes are its stable interface; the validator (`filter_H3`)
and the occurrences (`V21Occ.ne_of_linear`) both produce them.

The predicate `p` is opaque: the invariant is about the supplies the recursion hands out, not about
what `p` does below `a :: s'`. No condition on list elements is needed (W8), because the recursion
never applies or matches an element: this is why `filter` is in the class and a function applied to
an element taken from a list (`Admissible.apps`, `V10Tests.headApp`) is not.
-/

namespace Cleap.Bridge.V20Filter

open KicsLean (ID Supply NonDet)
open Cleap.Bridge.Regions (J7 meets disj_paths)

local notation "BL" => _root_.Bool.L
local notation "LL" => _root_.List.L

/-! ## H2 for the matcher on `Bool.L` -/

section Bool

variable {β : Type} [NonDet β]

/-- The defining equations of a generated one-level matcher on a `Bool.L` with two nullary
continuations (`List.filter.M1.G`). -/
structure IsCaseBoolG (G : (BL → β) → Nat → (Unit → β) → (Unit → β) → BL → β) : Prop where
  false : ∀ k n c c₁, G k n c c₁ .false = c ()
  true : ∀ k n c c₁, G k n c c₁ .true = c₁ ()
  choice : ∀ k n c c₁ i ars alts,
    G k n c c₁ (.choice i ars alts) = NonDet.choice i ars fun j => G k n c c₁ (alts j)
  fail : ∀ k n c c₁, G k n c c₁ .fail = NonDet.fail
  hole : ∀ k n c c₁ i, G k n c c₁ (.hole i) = _root_.Bool.L.narrow i k
  guard : ∀ k n c c₁ g cn x, G k n c c₁ (.guard g cn x) = NonDet.guard g cn (G k n c c₁ x)
  cut : ∀ k n c c₁, G k n c c₁ .cut = NonDet.cut

/-- The fuel levels of a generated matcher on a `Bool.L` (`List.filter.M1.L`). -/
structure IsCaseBoolL (M : Nat → (Unit → β) → (Unit → β) → BL → β)
    (G : (BL → β) → Nat → (Unit → β) → (Unit → β) → BL → β) : Prop where
  zero : ∀ c c₁ x, M 0 c c₁ x = G (fun _ => NonDet.cut) 0 c c₁ x
  succ : ∀ n c c₁ x, M (n + 1) c c₁ x = G (fun t => M n c c₁ t) (n + 1) c c₁ x

/-- The lower level a matcher's fuel `n` hands to a narrowed hole. -/
def lowerB (M : Nat → (Unit → β) → (Unit → β) → BL → β) (c c₁ : Unit → β) : Nat → BL → β
  | 0 => fun _ => NonDet.cut
  | n + 1 => M n c c₁

/-- **The continuation the scrutinee selects**, from the scrutinee alone (W6): `SelectsB n d π b`
when `d`, on the decision path `π` at fuel `n`, selects the first continuation (`b = false`) or the
second (`b = true`). A narrowed hole at fuel `n + 1` selects the first on alternative `0` and the
second on alternative `1`; at fuel `0` nothing. -/
inductive SelectsB : Nat → BL → List Nat → Bool → Prop
  | false {n : Nat} : SelectsB n .false [] false
  | true {n : Nat} : SelectsB n .true [] true
  | alt {n : Nat} {i : ID} {ars : List Nat} {alts : Nat → BL} {j : Nat} {π : List Nat} {b : Bool} :
      SelectsB n (alts j) π b → SelectsB n (.choice i ars alts) (j :: π) b
  | guard {n : Nat} {g : ID} {cn : KicsLean.Constraint} {x : BL} {π : List Nat} {b : Bool} :
      SelectsB n x π b → SelectsB n (.guard g cn x) π b
  | holeF {n : Nat} {i : ID} : SelectsB (n + 1) (.hole i) [0] false
  | holeT {n : Nat} {i : ID} : SelectsB (n + 1) (.hole i) [1] true

/-- **At most one selected continuation on a path.** -/
theorem SelectsB.unique {n : Nat} {d : BL} {π₁ π₂ : List Nat} {b₁ b₂ : Bool}
    (h₁ : SelectsB n d π₁ b₁) (h₂ : SelectsB n d π₂ b₂) (hπ : π₁ <+: π₂) : π₁ = π₂ ∧ b₁ = b₂ := by
  induction h₁ generalizing π₂ b₂ with
  | false => cases h₂; exact ⟨rfl, rfl⟩
  | true => cases h₂; exact ⟨rfl, rfl⟩
  | alt _ ih =>
    cases h₂ with
    | alt h₂ =>
      obtain ⟨t, ht⟩ := hπ
      simp only [List.cons_append, List.cons.injEq] at ht
      obtain ⟨rfl, ht⟩ := ht
      obtain ⟨e, e'⟩ := ih h₂ ⟨t, ht⟩
      exact ⟨e ▸ rfl, e'⟩
  | guard _ ih => cases h₂ with
    | guard h₂ => exact ih h₂ hπ
  | holeF =>
    cases h₂ with
    | holeF => exact ⟨rfl, rfl⟩
    | holeT => obtain ⟨t, ht⟩ := hπ; simp at ht
  | holeT =>
    cases h₂ with
    | holeF => obtain ⟨t, ht⟩ := hπ; simp at ht
    | holeT => exact ⟨rfl, rfl⟩

/-- The selected continuation's result. -/
def callOutB (c c₁ : Unit → β) : Bool → β
  | false => c ()
  | true => c₁ ()

/-- The output a path reaches, through choices and guards. -/
inductive ReachesD : β → List Nat → β → Prop
  | refl (t : β) : ReachesD t [] t
  | alt {i : ID} {ars : List Nat} {alts : Nat → β} {j : Nat} {π : List Nat} {t : β} :
      ReachesD (alts j) π t → ReachesD (NonDet.choice i ars alts) (j :: π) t
  | guard {g : ID} {c : KicsLean.Constraint} {x : β} {π : List Nat} {t : β} :
      ReachesD x π t → ReachesD (NonDet.guard g c x) π t

variable {M : Nat → (Unit → β) → (Unit → β) → BL → β}
  {G : (BL → β) → Nat → (Unit → β) → (Unit → β) → BL → β}

theorem caseBoolL_eq (hM : IsCaseBoolL M G) (n : Nat) (c c₁ : Unit → β) (x : BL) :
    M n c c₁ x = G (lowerB M c c₁ n) n c c₁ x := by
  cases n
  · exact hM.zero c c₁ x
  · exact hM.succ _ c c₁ x

theorem caseBoolL_false (hM : IsCaseBoolL M G) (hG : IsCaseBoolG G) (n : Nat) (c c₁ : Unit → β) :
    M n c c₁ .false = c () := by
  rw [caseBoolL_eq hM]; exact hG.false ..

theorem caseBoolL_true (hM : IsCaseBoolL M G) (hG : IsCaseBoolG G) (n : Nat) (c c₁ : Unit → β) :
    M n c c₁ .true = c₁ () := by
  rw [caseBoolL_eq hM]; exact hG.true ..

/-- **H2 for `Bool.L`, the selected continuation is the one used.** On a path on which the
scrutinee selects `b`, the matcher's result is continuation `b`, whatever the continuations are. -/
theorem caseBoolL_selected (hM : IsCaseBoolL M G) (hG : IsCaseBoolG G) (c c₁ : Unit → β) :
    ∀ {n : Nat} {d : BL} {π : List Nat} {b : Bool}, SelectsB n d π b →
      ReachesD (M n c c₁ d) π (callOutB c c₁ b) := by
  intro n d π b h
  induction h with
  | false => rw [caseBoolL_false hM hG]; exact .refl _
  | true => rw [caseBoolL_true hM hG]; exact .refl _
  | alt _ ih => rw [caseBoolL_eq hM] at ih; rw [caseBoolL_eq hM, hG.choice]; exact .alt ih
  | guard _ ih => rw [caseBoolL_eq hM] at ih; rw [caseBoolL_eq hM, hG.guard]; exact .guard ih
  | @holeF n i =>
    rw [caseBoolL_eq hM, hG.hole]
    exact .alt (j := 0) (show ReachesD (M n c c₁ .false) [] _ by
      rw [caseBoolL_false hM hG]; exact .refl _)
  | @holeT n i =>
    rw [caseBoolL_eq hM, hG.hole]
    exact .alt (j := 1) (show ReachesD (M n c c₁ .true) [] _ by
      rw [caseBoolL_true hM hG]; exact .refl _)

/-- **H2 for `Bool.L`, adequacy.** The matcher depends on its continuations only at the ones the
scrutinee selects. -/
theorem caseBoolL_adequate (hM : IsCaseBoolL M G) (hG : IsCaseBoolG G) (n : Nat) (d : BL)
    (c c' c₁ c₁' : Unit → β)
    (h : ∀ π b, SelectsB n d π b → callOutB c c₁ b = callOutB c' c₁' b) :
    M n c c₁ d = M n c' c₁' d := by
  induction d with
  | false => rw [caseBoolL_false hM hG, caseBoolL_false hM hG]; exact h [] false .false
  | true => rw [caseBoolL_true hM hG, caseBoolL_true hM hG]; exact h [] true .true
  | choice i ars alts ih =>
    rw [caseBoolL_eq hM, hG.choice, caseBoolL_eq hM, hG.choice]
    congr 1; funext j
    rw [← caseBoolL_eq hM, ← caseBoolL_eq hM]
    exact ih j fun π b hs => h (j :: π) b (.alt hs)
  | fail => rw [caseBoolL_eq hM, hG.fail, caseBoolL_eq hM, hG.fail]
  | hole i =>
    rw [caseBoolL_eq hM, hG.hole, caseBoolL_eq hM, hG.hole]
    cases n with
    | zero => rfl
    | succ n =>
      unfold _root_.Bool.L.narrow
      congr 1; funext j
      rcases j with _ | _ | j
      · show M n c c₁ .false = M n c' c₁' .false
        rw [caseBoolL_false hM hG, caseBoolL_false hM hG]; exact h [0] false .holeF
      · show M n c c₁ .true = M n c' c₁' .true
        rw [caseBoolL_true hM hG, caseBoolL_true hM hG]; exact h [1] true .holeT
      · rfl
  | guard g cn x ih =>
    rw [caseBoolL_eq hM, hG.guard, caseBoolL_eq hM, hG.guard, ← caseBoolL_eq hM, ← caseBoolL_eq hM,
      ih fun π b hs => h π b (.guard hs)]
  | cut => rw [caseBoolL_eq hM, hG.cut, caseBoolL_eq hM, hG.cut]

end Bool

/-! ## The class: a list recursion handing its recursive calls to a matcher's continuations -/

section Filter

variable {α : Type} [NonDet α]

/-- A predicate on elements, taking a supply. -/
abbrev Pred (α : Type) := Supply → α → BL

/-- **One level of the class** (Fable's ruling on V20.2): on `cons h t`, the matcher `M` at the
level's fuel, on `d := p (site a s) h`, with the recursive calls at `site j₁ s` and `site j₂ s`
under the supply-free contexts `C₁`, `C₂`; a narrowed hole continues with `k` at the same supply. -/
structure IsFilterG (G : (Supply → Pred α → LL α → LL α) → Nat → Supply → Pred α → LL α → LL α)
    (M : Nat → (Unit → LL α) → (Unit → LL α) → BL → LL α) (a j₁ j₂ : Nat)
    (C₁ C₂ : α → LL α → LL α) : Prop where
  nil : ∀ k n s p, G k n s p .nil = .nil
  cons : ∀ k n s p h t, G k n s p (.cons h t) =
    M n (fun _ => C₁ h (G k n (Cleap.Supply.site j₁ s) p t))
      (fun _ => C₂ h (G k n (Cleap.Supply.site j₂ s) p t)) (p (Cleap.Supply.site a s) h)
  choice : ∀ k n s p i ars alts,
    G k n s p (.choice i ars alts) = NonDet.choice i ars fun j => G k n s p (alts j)
  fail : ∀ k n s p, G k n s p .fail = NonDet.fail
  hole : ∀ k n s p i, G k n s p (.hole i) = _root_.List.L.narrow i (k s p)
  guard : ∀ k n s p g c x, G k n s p (.guard g c x) = NonDet.guard g c (G k n s p x)
  cut : ∀ k n s p, G k n s p .cut = NonDet.cut

/-- The fuel levels of the class (`List.filter.L`). -/
structure IsFilterL (L : Nat → Supply → Pred α → LL α → LL α)
    (G : (Supply → Pred α → LL α → LL α) → Nat → Supply → Pred α → LL α → LL α) : Prop where
  zero : ∀ s p x, L 0 s p x = G (fun _ _ _ => NonDet.cut) 0 s p x
  succ : ∀ n s p x, L (n + 1) s p x = G (fun s p t => L n s p t) (n + 1) s p x

/-- The lower level fuel `n` hands to a narrowed hole. -/
def lowerF (L : Nat → Supply → Pred α → LL α → LL α) : Nat → Supply → Pred α → LL α → LL α
  | 0 => fun _ _ _ => NonDet.cut
  | n + 1 => fun s p t => L n s p t

omit [NonDet α] in
theorem filterL_eq {L : Nat → Supply → Pred α → LL α → LL α}
    {G : (Supply → Pred α → LL α → LL α) → Nat → Supply → Pred α → LL α → LL α}
    (hL : IsFilterL L G) (n : Nat) (s : Supply) (p : Pred α) (x : LL α) :
    L n s p x = G (lowerF L n) n s p x := by
  cases n
  · exact hL.zero s p x
  · exact hL.succ _ s p x

/-- **Invocations of the class** (`InvokedF a j₁ j₂ p n s x π k m s' h t`): the recursion at fuel
`n`, supply `s`, on `x`, on the input path `π`, invokes its step at depth `k`, fuel `m`, supply
`s'` on `cons h t`. One rule per equation: `cons` is an invocation (`here`); its recursive call at
`site j₁ s` runs on the paths on which `d` selects the first continuation (`deeper₁`), the one at
`site j₂ s` on those on which it selects the second (`deeper₂`); a choice continues in the
alternative the path picks; a guard continues; a narrowed hole is `nil` (no invocation) or a
`cons` of two holes at the same supply, one fuel level down. -/
inductive InvokedF (a j₁ j₂ : Nat) (p : Pred α) :
    Nat → Supply → LL α → List Nat → Nat → Nat → Supply → α → LL α → Prop
  | here {n : Nat} {s : Supply} {h : α} {t : LL α} : InvokedF a j₁ j₂ p n s (.cons h t) [] 0 n s h t
  | deeper₁ {n : Nat} {s : Supply} {h : α} {t : LL α} {πd π : List Nat} {k m : Nat} {s' : Supply}
      {h' : α} {t' : LL α} :
      SelectsB n (p (Cleap.Supply.site a s) h) πd false →
      InvokedF a j₁ j₂ p n (Cleap.Supply.site j₁ s) t π k m s' h' t' →
      InvokedF a j₁ j₂ p n s (.cons h t) (πd ++ π) (k + 1) m s' h' t'
  | deeper₂ {n : Nat} {s : Supply} {h : α} {t : LL α} {πd π : List Nat} {k m : Nat} {s' : Supply}
      {h' : α} {t' : LL α} :
      SelectsB n (p (Cleap.Supply.site a s) h) πd true →
      InvokedF a j₁ j₂ p n (Cleap.Supply.site j₂ s) t π k m s' h' t' →
      InvokedF a j₁ j₂ p n s (.cons h t) (πd ++ π) (k + 1) m s' h' t'
  | alt {n : Nat} {s : Supply} {i : ID} {ars : List Nat} {alts : Nat → LL α} {j : Nat}
      {π : List Nat} {k m : Nat} {s' : Supply} {h : α} {t : LL α} :
      InvokedF a j₁ j₂ p n s (alts j) π k m s' h t →
      InvokedF a j₁ j₂ p n s (.choice i ars alts) (j :: π) k m s' h t
  | guard {n : Nat} {s : Supply} {g : ID} {c : KicsLean.Constraint} {x : LL α} {π : List Nat}
      {k m : Nat} {s' : Supply} {h : α} {t : LL α} :
      InvokedF a j₁ j₂ p n s x π k m s' h t → InvokedF a j₁ j₂ p n s (.guard g c x) π k m s' h t
  | hole {n : Nat} {s : Supply} {i : ID} {π : List Nat} {k m : Nat} {s' : Supply} {h : α}
      {t : LL α} :
      InvokedF a j₁ j₂ p n s (.cons (NonDet.hole (.child 0 i)) (NonDet.hole (.child 1 i))) π k m s' h t →
      InvokedF a j₁ j₂ p (n + 1) s (.hole i) (1 :: π) k m s' h t

/-- **The step at depth `k` receives `w ++ s`**, `w` a word over `{j₁, j₂}` of length `k`. -/
theorem InvokedF.supply {a j₁ j₂ : Nat} {p : Pred α} {n : Nat} {s : Supply} {x : LL α}
    {π : List Nat} {k m : Nat} {s' : Supply} {h : α} {t : LL α}
    (hi : InvokedF a j₁ j₂ p n s x π k m s' h t) :
    ∃ w : List Nat, s' = w ++ s ∧ w.length = k ∧ ∀ d ∈ w, d = j₁ ∨ d = j₂ := by
  induction hi with
  | here => exact ⟨[], rfl, rfl, by simp⟩
  | deeper₁ _ _ ih =>
    obtain ⟨w, rfl, hw, hd⟩ := ih
    refine ⟨w ++ [j₁], by simp [Cleap.Supply.site], by simp [hw], ?_⟩
    intro d hdw
    rcases List.mem_append.mp hdw with h | h
    · exact hd d h
    · simp at h; exact .inl h
  | deeper₂ _ _ ih =>
    obtain ⟨w, rfl, hw, hd⟩ := ih
    refine ⟨w ++ [j₂], by simp [Cleap.Supply.site], by simp [hw], ?_⟩
    intro d hdw
    rcases List.mem_append.mp hdw with h | h
    · exact hd d h
    · simp at h; exact .inr h
  | alt _ ih => exact ih
  | guard _ ih => exact ih
  | hole _ ih => exact ih

/-- Two prefixes of one list are comparable. -/
theorem prefix_comparable {l₁ l₂ l : List Nat} (h₁ : l₁ <+: l) (h₂ : l₂ <+: l) :
    l₁ <+: l₂ ∨ l₂ <+: l₁ := by
  rcases Nat.le_total l₁.length l₂.length with h | h
  · exact .inl (List.prefix_of_prefix_length_le h₁ h₂ h)
  · exact .inr (List.prefix_of_prefix_length_le h₂ h₁ h)

/-- **At most one invocation per depth on a path.** Two invocations at the same depth whose input
paths lie on one path are the same invocation: the matcher selects one continuation per path, and
choices are exclusive alternatives. -/
theorem InvokedF.unique {a j₁ j₂ : Nat} {p : Pred α} {n : Nat} {s : Supply} {x : LL α}
    {π₁ π₂ : List Nat} {k m₁ m₂ : Nat} {s₁ s₂ : Supply} {h₁ h₂ : α} {t₁ t₂ : LL α}
    (i₁ : InvokedF a j₁ j₂ p n s x π₁ k m₁ s₁ h₁ t₁) (i₂ : InvokedF a j₁ j₂ p n s x π₂ k m₂ s₂ h₂ t₂)
    (hπ : π₁ <+: π₂) : π₁ = π₂ ∧ m₁ = m₂ ∧ s₁ = s₂ ∧ h₁ = h₂ ∧ t₁ = t₂ := by
  induction i₁ generalizing π₂ m₂ s₂ h₂ t₂ with
  | here => cases i₂ with
    | here => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | @deeper₁ n s h t πd π k m s' h' t' sel _ ih =>
    cases i₂ with
    | @deeper₁ _ _ _ _ πd₂ π₂' _ _ _ _ _ sel₂ i₂ =>
      have hd : πd₂ <+: πd₂ ++ π₂' := List.prefix_append _ _
      rcases prefix_comparable ((List.prefix_append πd π).trans hπ) hd with hc | hc
      · obtain ⟨rfl, -⟩ := sel.unique sel₂ hc
        obtain ⟨e, h⟩ := ih i₂ ((List.prefix_append_right_inj _).mp hπ)
        exact ⟨e ▸ rfl, h⟩
      · obtain ⟨rfl, -⟩ := sel₂.unique sel hc
        obtain ⟨e, h⟩ := ih i₂ ((List.prefix_append_right_inj _).mp hπ)
        exact ⟨e ▸ rfl, h⟩
    | @deeper₂ _ _ _ _ πd₂ π₂' _ _ _ _ _ sel₂ i₂ =>
      have hd : πd₂ <+: πd₂ ++ π₂' := List.prefix_append _ _
      rcases prefix_comparable ((List.prefix_append πd π).trans hπ) hd with hc | hc
      · exact absurd (sel.unique sel₂ hc).2 (by decide)
      · exact absurd (sel₂.unique sel hc).2 (by decide)
  | @deeper₂ n s h t πd π k m s' h' t' sel _ ih =>
    cases i₂ with
    | @deeper₁ _ _ _ _ πd₂ π₂' _ _ _ _ _ sel₂ i₂ =>
      have hd : πd₂ <+: πd₂ ++ π₂' := List.prefix_append _ _
      rcases prefix_comparable ((List.prefix_append πd π).trans hπ) hd with hc | hc
      · exact absurd (sel.unique sel₂ hc).2 (by decide)
      · exact absurd (sel₂.unique sel hc).2 (by decide)
    | @deeper₂ _ _ _ _ πd₂ π₂' _ _ _ _ _ sel₂ i₂ =>
      have hd : πd₂ <+: πd₂ ++ π₂' := List.prefix_append _ _
      rcases prefix_comparable ((List.prefix_append πd π).trans hπ) hd with hc | hc
      · obtain ⟨rfl, -⟩ := sel.unique sel₂ hc
        obtain ⟨e, h⟩ := ih i₂ ((List.prefix_append_right_inj _).mp hπ)
        exact ⟨e ▸ rfl, h⟩
      · obtain ⟨rfl, -⟩ := sel₂.unique sel hc
        obtain ⟨e, h⟩ := ih i₂ ((List.prefix_append_right_inj _).mp hπ)
        exact ⟨e ▸ rfl, h⟩
  | alt _ ih => cases i₂ with
    | alt i₂ =>
      obtain ⟨t, ht⟩ := hπ
      simp only [List.cons_append, List.cons.injEq] at ht
      obtain ⟨rfl, ht⟩ := ht
      obtain ⟨e, h⟩ := ih i₂ ⟨t, ht⟩
      exact ⟨e ▸ rfl, h⟩
  | guard _ ih => cases i₂ with
    | guard i₂ => exact ih i₂ hπ
  | hole _ ih => cases i₂ with
    | hole i₂ =>
      obtain ⟨t, ht⟩ := hπ
      simp only [List.cons_append, List.cons.injEq] at ht
      obtain ⟨e, h⟩ := ih i₂ ⟨t, ht.2⟩
      exact ⟨e ▸ rfl, h⟩

/-- **Adequacy for the class, stated for any relation** (W4): the recursion depends on its
predicate only at the listed invocations, with their supply and element. -/
def FAdequate (L : Nat → Supply → Pred α → LL α → LL α) (a n : Nat) (s : Supply) (p : Pred α)
    (x : LL α) (I : List Nat → Nat → Nat → Supply → α → LL α → Prop) : Prop :=
  ∀ p' : Pred α, (∀ π k m s' h t, I π k m s' h t →
    p (Cleap.Supply.site a s') h = p' (Cleap.Supply.site a s') h) → L n s p x = L n s p' x

variable {L : Nat → Supply → Pred α → LL α → LL α}
  {G : (Supply → Pred α → LL α → LL α) → Nat → Supply → Pred α → LL α → LL α}
  {M : Nat → (Unit → LL α) → (Unit → LL α) → BL → LL α}
  {MG : (BL → LL α) → Nat → (Unit → LL α) → (Unit → LL α) → BL → LL α}
  {a j₁ j₂ : Nat} {C₁ C₂ : α → LL α → LL α}

/-- One fuel level of adequacy, given the narrowed hole's case. -/
theorem filter_adequate_level (hL : IsFilterL L G) (hG : IsFilterG G M a j₁ j₂ C₁ C₂)
    (hM : IsCaseBoolL M MG) (hMG : IsCaseBoolG MG) (p p' : Pred α) (n : Nat)
    (hhole : ∀ s i, (∀ π k m s' h t, InvokedF a j₁ j₂ p n s (.hole i) π k m s' h t →
        p (Cleap.Supply.site a s') h = p' (Cleap.Supply.site a s') h) →
      L n s p (.hole i) = L n s p' (.hole i)) :
    ∀ (x : LL α) (s : Supply), (∀ π k m s' h t, InvokedF a j₁ j₂ p n s x π k m s' h t →
        p (Cleap.Supply.site a s') h = p' (Cleap.Supply.site a s') h) →
      L n s p x = L n s p' x := by
  intro x
  induction x with
  | nil => intro s _; rw [filterL_eq hL, hG.nil, filterL_eq hL, hG.nil]
  | cons h t ih =>
    intro s hyp
    rw [filterL_eq hL, hG.cons, filterL_eq hL n s p', hG.cons, ← filterL_eq hL, ← filterL_eq hL,
      ← filterL_eq hL, ← filterL_eq hL, ← hyp [] 0 n s h t .here]
    apply caseBoolL_adequate hM hMG
    intro πd b sel
    cases b with
    | false =>
      show C₁ h (L n _ p t) = C₁ h (L n _ p' t)
      rw [ih _ fun π k m s' h' t' hi => hyp _ _ _ _ _ _ (.deeper₁ sel hi)]
    | true =>
      show C₂ h (L n _ p t) = C₂ h (L n _ p' t)
      rw [ih _ fun π k m s' h' t' hi => hyp _ _ _ _ _ _ (.deeper₂ sel hi)]
  | choice i ars alts ih =>
    intro s hyp
    rw [filterL_eq hL, hG.choice, filterL_eq hL n s p', hG.choice]
    congr 1; funext j
    rw [← filterL_eq hL, ← filterL_eq hL]
    exact ih j s fun π k m s' h t hi => hyp _ _ _ _ _ _ (.alt hi)
  | fail => intro s _; rw [filterL_eq hL, hG.fail, filterL_eq hL n s p', hG.fail]
  | hole i => exact fun s hyp => hhole s i hyp
  | guard g c x ih =>
    intro s hyp
    rw [filterL_eq hL, hG.guard, filterL_eq hL n s p', hG.guard, ← filterL_eq hL, ← filterL_eq hL,
      ih s fun π k m s' h t hi => hyp _ _ _ _ _ _ (.guard hi)]
  | cut => intro s _; rw [filterL_eq hL, hG.cut, filterL_eq hL n s p', hG.cut]

/-- **Adequacy for the class**: two predicates that agree at every invocation `InvokedF` lists
(for the first) give the same recursion, at every fuel, supply and list. So every application of
the predicate the equations make is in the relation. -/
theorem filter_adequate (hL : IsFilterL L G) (hG : IsFilterG G M a j₁ j₂ C₁ C₂)
    (hM : IsCaseBoolL M MG) (hMG : IsCaseBoolG MG) (n : Nat) (s : Supply) (p : Pred α)
    (x : LL α) : FAdequate L a n s p x (InvokedF a j₁ j₂ p n s x) := by
  intro p' hyp
  induction n generalizing s x with
  | zero =>
    refine filter_adequate_level hL hG hM hMG p p' 0 (fun s i _ => ?_) x s hyp
    rw [filterL_eq hL, hG.hole, filterL_eq hL, hG.hole]; rfl
  | succ n ihn =>
    refine filter_adequate_level hL hG hM hMG p p' (n + 1) (fun s i hh => ?_) x s hyp
    rw [filterL_eq hL, hG.hole, filterL_eq hL, hG.hole]
    unfold _root_.List.L.narrow
    congr 1; funext j
    rcases j with _ | _ | j
    · show L n s p .nil = L n s p' .nil
      rw [filterL_eq hL, hG.nil, filterL_eq hL, hG.nil]
    · exact ihn s _ fun π k m s' h t hi => hh _ _ _ _ _ _ (.hole hi)
    · rfl

/-- The invocations of the class, as `J7` reads them: the depth is the index. -/
def filterInv (a j₁ j₂ : Nat) (p : Pred α) (n : Nat) (x : LL α) (s π : List Nat) (k : Nat)
    (s' : List Nat) : Prop :=
  ∃ m h t, InvokedF a j₁ j₂ p n s x π k m s' h t

/-- Fresh digits after words of different lengths over digits other than `a` don't meet. -/
theorem meets_words {a j₁ j₂ : Nat} {w₁ w₂ : List Nat} (ha₁ : a ≠ j₁) (ha₂ : a ≠ j₂)
    (hw₁ : ∀ d ∈ w₁, d = j₁ ∨ d = j₂) (hw₂ : ∀ d ∈ w₂, d = j₁ ∨ d = j₂)
    (hk : w₁.length ≠ w₂.length) : meets (a :: w₁) (a :: w₂) = false := by
  have key : ∀ {u v : List Nat}, (∀ d ∈ v, d = j₁ ∨ d = j₂) → u.length ≠ v.length →
      ¬ (a :: u) <:+ (a :: v) := by
    intro u v hv huv h
    rcases List.suffix_cons_iff.mp h with e | h
    · exact huv (by simpa using congrArg List.length e)
    · rcases hv a (h.subset List.mem_cons_self) with e | e
      · exact ha₁ e
      · exact ha₂ e
  unfold meets
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
  exact ⟨key hw₂ hk, key hw₁ (Ne.symm hk)⟩

/-- **J7 for the class.** If the predicate's digit is neither recursive call's, distinct
invocations on one path receive fresh regions disjoint after rebasing. -/
theorem filter_J7 (ha₁ : a ≠ j₁) (ha₂ : a ≠ j₂) (p : Pred α) (n : Nat) (x : LL α) :
    J7 [a] (filterInv a j₁ j₂ p n x) := by
  intro s π₁ π₂ k₁ k₂ s₁ s₂ ⟨m₁, h₁, t₁, i₁⟩ ⟨m₂, h₂, t₂, i₂⟩ hπ
  by_cases hk : k₁ = k₂
  · subst hk
    obtain ⟨e, -, e', -⟩ := InvokedF.unique i₁ i₂ hπ
    exact .inl ⟨e, rfl, e'⟩
  · obtain ⟨w₁, rfl, hl₁, hw₁⟩ := i₁.supply
    obtain ⟨w₂, rfl, hl₂, hw₂⟩ := i₂.supply
    refine .inr ⟨w₁, w₂, rfl, rfl, ?_⟩
    intro a₁ ha₁' a₂ ha₂' b
    simp only [List.mem_singleton] at ha₁' ha₂'
    subst ha₁' ha₂'
    exact disj_paths (meets_words ha₁ ha₂ hw₁ hw₂ (by rw [hl₁, hl₂]; exact hk)) b

/-- **The invariant of the class** (Fable's ruling on V20.2; what G3 protects is more, see the
module's documentation): the relation is tied to
the generated recursion (adequacy, at every supply), distinct invocations on one path allocate in
disjoint fresh regions (V19's `J7` with `A = [a]`), and on one path at most one invocation per
depth. The per-closure form G3 needs follows: each closure of each invocation runs at most once on
a path (`G3Inv.closure_once`). -/
def G3Inv (L : Nat → Supply → Pred α → LL α → LL α) (a j₁ j₂ n : Nat) (p : Pred α) (x : LL α) :
    Prop :=
  (∀ s, FAdequate L a n s p x (InvokedF a j₁ j₂ p n s x)) ∧
  J7 [a] (filterInv a j₁ j₂ p n x) ∧
  (∀ {s : Supply} {π₁ π₂ : List Nat} {k m₁ m₂ : Nat} {s₁ s₂ : Supply} {h₁ h₂ : α} {t₁ t₂ : LL α},
    InvokedF a j₁ j₂ p n s x π₁ k m₁ s₁ h₁ t₁ → InvokedF a j₁ j₂ p n s x π₂ k m₂ s₂ h₂ t₂ →
    π₁ <+: π₂ → π₁ = π₂ ∧ m₁ = m₂ ∧ s₁ = s₂ ∧ h₁ = h₂ ∧ t₁ = t₂)

/-- **The class has the invariant G3 guards**, for every fuel, predicate and list, from the
defining equations and `a ∉ {j₁, j₂}`. -/
theorem filterClass_inv (hL : IsFilterL L G) (hG : IsFilterG G M a j₁ j₂ C₁ C₂)
    (hM : IsCaseBoolL M MG) (hMG : IsCaseBoolG MG) (ha₁ : a ≠ j₁) (ha₂ : a ≠ j₂) :
    ∀ n p x, G3Inv L a j₁ j₂ n p x :=
  fun n p x => ⟨fun s => filter_adequate hL hG hM hMG n s p x, filter_J7 ha₁ ha₂ p n x,
    fun i₁ i₂ hπ => InvokedF.unique i₁ i₂ hπ⟩

/-- **Per closure** (W5): on one path, the recursive call at `site j₁ s'` of the invocation at
depth `k` runs at most once: two invocations at depth `k + 1` on one path are the same. -/
theorem G3Inv.closure_once {n : Nat} {p : Pred α} {x : LL α} (hI : G3Inv L a j₁ j₂ n p x)
    {s : Supply} {π₁ π₂ : List Nat} {k m₁ m₂ : Nat} {s₁ s₂ : Supply} {h₁ h₂ : α} {t₁ t₂ : LL α}
    (i₁ : InvokedF a j₁ j₂ p n s x π₁ (k + 1) m₁ s₁ h₁ t₁)
    (i₂ : InvokedF a j₁ j₂ p n s x π₂ (k + 1) m₂ s₂ h₂ t₂) (hπ : π₁ <+: π₂) : s₁ = s₂ :=
  (hI.2.2 i₁ i₂ hπ).2.2.1

/-! ### T3 for the class -/

/-- The empty relation is unique (vacuously) and **not adequate**: on a one-element list the
recursion applies its predicate. -/
theorem filter_empty_not_adequate [Inhabited α] (hL : IsFilterL L G) (hG : IsFilterG G M a j₁ j₂ C₁ C₂)
    (hM : IsCaseBoolL M MG) (hMG : IsCaseBoolG MG) (hne : C₁ (default : α) .nil ≠ C₂ default .nil)
    (s : Supply) :
    ¬ FAdequate L a 0 s (fun _ _ => .false) (.cons default .nil) fun _ _ _ _ _ _ => False := by
  intro h
  have := h (fun _ _ => .true) (fun _ _ _ _ _ _ f => f.elim)
  rw [filterL_eq hL, hG.cons, filterL_eq hL, hG.cons, caseBoolL_false hM hMG, caseBoolL_true hM hMG,
    ← filterL_eq hL, ← filterL_eq hL, filterL_eq hL 0 _ _ .nil, hG.nil, filterL_eq hL 0 _ _ .nil,
    hG.nil] at this
  exact hne this

/-! ## H3: from the validator's acceptance -/

section H3

open Cleap.Bridge.Regions (Record Use UseKind Callee validate validate_sound identCheck_shared inside)

/-- Two uses of the unit's own body at the one-digit paths `[d]` and `[e]`, with distinct
identities, neither inside the other's callee. -/
def pairAt (r : Record) (d e : Nat) : Bool :=
  r.unit.any fun u => r.unit.any fun v =>
    u.path == [d] && v.path == [e] && u.ident != v.ident && !inside u v && !inside v u

/-- **The record's shape for the class** (decidable): the predicate's digit `a` delegated to a
parameter, and each recursive call's digit `j₁`, `j₂` delegated to the level, as two uses apart from
the predicate's. -/
def shapeOK (r : Record) (a j₁ j₂ : Nat) : Bool :=
  r.unit.any (fun u => u.path == [a] && match u.kind with
    | .delegate (.param _) => true | _ => false) &&
  r.unit.any (fun u => u.path == [j₁] && u.kind == .delegate .self) &&
  r.unit.any (fun u => u.path == [j₂] && u.kind == .delegate .self) &&
  pairAt r a j₁ && pairAt r a j₂

/-- From a record that passes the identity check, two digits paired apart are distinct. -/
theorem ne_of_pairAt {r : Record} (hid : Cleap.Bridge.Regions.identCheck (r.at none) = .ok ())
    {d e : Nat} (h : pairAt r d e = true) : d ≠ e := by
  rintro rfl
  simp only [pairAt, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    Bool.not_eq_true'] at h
  obtain ⟨u, hu, v, hv, ⟨⟨⟨⟨hpu, hpv⟩, hne⟩, hi⟩, hi'⟩⟩ := h
  exact identCheck_shared (sum := r.at none) hu hv hne hi hi' (hpu.trans hpv.symm) hid

/-- **H3 (W7).** A recursion of the class whose body the validator accepts against a record of the
class's shape has the invariant G3 guards, for every fuel, predicate and list. The record's digits
are the equations' (`IsFilterG` states them as literals, so the kernel checks them by `rfl`), and
`shapeOK` ties the same digits to the record; the validator's acceptance gives, through its
identity check (`validate_sound`), that the predicate's digit is neither recursive call's. The
occurrences enter only through `validate`; the trusted reader's `fault = none` for the closures
(trust in the lifter's consumers) is not used: the matcher's selection (H2) replaces it. -/
theorem filter_H3 {L : Nat → Supply → Pred α → LL α → LL α}
    {G : (Supply → Pred α → LL α → LL α) → Nat → Supply → Pred α → LL α → LL α}
    {M : Nat → (Unit → LL α) → (Unit → LL α) → BL → LL α}
    {MG : (BL → LL α) → Nat → (Unit → LL α) → (Unit → LL α) → BL → LL α}
    {a j₁ j₂ : Nat} {C₁ C₂ : α → LL α → LL α}
    (hL : IsFilterL L G) (hG : IsFilterG G M a j₁ j₂ C₁ C₂) (hM : IsCaseBoolL M MG)
    (hMG : IsCaseBoolG MG) {r : Record} {occs : List Cleap.Bridge.Regions.Occ}
    (hv : validate r occs = none) (hr : shapeOK r a j₁ j₂ = true) :
    ∀ n p x, G3Inv L a j₁ j₂ n p x := by
  have hid := ((validate_sound hv).2.2 none (List.mem_cons_self ..)).2.1
  simp only [shapeOK, Bool.and_eq_true] at hr
  exact filterClass_inv hL hG hM hMG (ne_of_pairAt hid hr.1.2) (ne_of_pairAt hid hr.2)

end H3

end Filter

end Cleap.Bridge.V20Filter
