import Cleap.Bridge.REP113Ends

/-!
# Cleap.Bridge.REP113Kinds: two kinds of environments where the ends are enough (step REP113)

Brief REP113 of the work packages after #1033 (#1147); doc/DESIGN.md D24, D33, Q22. Neither condition mentions the
pieces or the places.

* **`wide_twice`**: each value of `x₂` is shown by at most two of its runs. One end can't stand for two runs, since it
  would have to leave as many ways to read `x₁` as the two together.
* `colour`, `blocks`: how often the value changes along a tree of values.
* **`enough_firm`**: `x₂` can show both values, and shows them in the same tree if `x₁` is read first (`Firm`). A
  piece in the middle of `x₂` has fewer changes of the value before it than a client sees at the start.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open Tr

variable {S : Type} {W : World S} {s : S} {R R' : Pc}

/-! ## Each value at most twice -/

section Sums

variable {β : Type} {f g : β → Nat}

theorem mem_le {D : Tr β} {x : β} (hx : D.Mem x) : f x ≤ D.sum f := by
  induction D with
  | leaf _ => cases hx; exact Nat.le_refl _
  | node _ _ _ h₁ h₂ =>
    exact hx.elim (fun hx => Nat.le_trans (h₁ hx) (Nat.le_add_right ..))
      fun hx => Nat.le_trans (h₂ hx) (Nat.le_add_left ..)

theorem le_mul_sum (h : ∀ x, 1 ≤ g x) (D : Tr β) : D.sum f ≤ D.sum fun x => f x * g x :=
  sum_le fun x _ => Nat.le_mul_of_pos_right _ (h x)

/-- A sum of `1` comes from one leaf. -/
theorem one_leaf : ∀ {D : Tr β}, D.sum f = 1 → ∃ y, D.Mem y ∧ f y = 1 ∧ (D.sum fun x => f x * g x) = g y
  | .leaf y, h => ⟨y, rfl, h, by show f y * g y = _; rw [show f y = 1 from h, Nat.one_mul]⟩
  | .node _ l r, h => by
    change l.sum f + r.sum f = 1 at h
    have none : ∀ {t : Tr β}, t.sum f = 0 → (t.sum fun x => f x * g x) = 0 := fun h => zero_sum fun x hx => by
      rw [show f x = 0 from Nat.eq_zero_of_le_zero (h ▸ mem_le (f := f) hx), Nat.zero_mul]
    rcases Nat.eq_zero_or_pos (l.sum f) with z | z
    · obtain ⟨y, hy, e, a⟩ := one_leaf (D := r) (by omega)
      refine ⟨y, .inr hy, e, ?_⟩
      show l.sum _ + r.sum _ = _
      rw [none z, a, Nat.zero_add]
    · obtain ⟨y, hy, e, a⟩ := one_leaf (D := l) (by omega)
      refine ⟨y, .inl hy, e, ?_⟩
      show l.sum _ + r.sum _ = _
      rw [none (t := r) (by omega), a, Nat.add_zero]

/-- One of two or more counted leaves has less than the sum. -/
theorem lt_mul_sum (h : ∀ x, 1 ≤ g x) {x : β} (e : f x = 1) : ∀ {D : Tr β}, 2 ≤ D.sum f → D.Mem x →
    g x < D.sum fun x => f x * g x
  | .leaf y, two, hx => by cases hx; rw [show (Tr.leaf x).sum f = 1 from e] at two; exact absurd two (by decide)
  | .node _ l r, two, hx => by
    change 2 ≤ l.sum f + r.sum f at two
    have own : ∀ {t : Tr β}, t.Mem x → g x ≤ t.sum fun x => f x * g x := fun hx =>
      Nat.le_trans (Nat.le_of_eq (by rw [e, Nat.one_mul])) (mem_le (f := fun x => f x * g x) hx)
    have a := le_mul_sum (f := f) h l
    have b := le_mul_sum (f := f) h r
    show g x < l.sum _ + r.sum _
    rcases hx with hx | hx
    · by_cases i : 2 ≤ l.sum f
      · have := lt_mul_sum h e i hx; omega
      · have := own hx; omega
    · by_cases i : 2 ≤ r.sum f
      · have := lt_mul_sum h e i hx; omega
      · have := own hx; omega

end Sums

/-- **Each value is shown by at most two runs of `x₂`.** -/
theorem wide_twice (h : ∀ w, (W.ask true s).sum (cnt W w) ≤ 2) : Wide W s := by
  intro b D k _ c w
  have k' := fun y hy => (k y hy).1
  have e := with_ends k' c w
  rw [cnt_start_sum]
  have a := h w
  have pos : ∀ y : Bool × S, 1 ≤ (W.ask false y.2).size := fun y => size_pos _
  rcases Nat.lt_or_ge (D.sum (cnt W w)) 1 with i | i
  · have z := (none_iff (W := W) (D := D) w).mp (by omega)
    have := (none_iff (W := W) (D := W.ask true s) w).mpr (e.trans z)
    omega
  rcases Nat.lt_or_ge (D.sum (cnt W w)) 2 with j | j
  · refine Nat.le_trans (Nat.le_of_not_lt fun two => ?_) i
    obtain ⟨y, hy, one, a⟩ := one_leaf (g := fun y => (W.ask false y.2).size) (show D.sum (cnt W w) = 1 by omega)
    rw [a] at e
    obtain ⟨⟨v, ky⟩, p⟩ := k y hy
    rcases p with p | ⟨u, hu, e'⟩
    · have := le_mul_sum (f := cnt W w) pos (W.ask true s)
      rw [e, p.size] at this
      omega
    · have one' : cnt W w u = 1 := by
        unfold cnt at one ⊢
        rw [e']; exact one
      have := lt_mul_sum pos one' two hu
      rw [e, e'] at this
      exact Nat.lt_irrefl _ this
  · omega

/-! ## How often the value changes -/

/-- The value at all leaves, if it is one. -/
def colour : Tr Bool → Option Bool
  | .leaf v => some v
  | .node _ l r => if colour l = colour r then colour l else none

/-- The number of largest parts with one value. -/
def blocks : Tr Bool → Nat
  | .leaf _ => 1
  | .node p l r => if (colour (.node p l r)).isSome then 1 else blocks l + blocks r

theorem blocks_one {t : Tr Bool} {v : Bool} (h : colour t = some v) : blocks t = 1 := by
  cases t with
  | leaf _ => rfl
  | node p l r => unfold blocks; rw [h]; rfl

theorem blocks_pos (t : Tr Bool) : 1 ≤ blocks t := by
  induction t with
  | leaf _ => exact Nat.le_refl 1
  | node p l r h₁ _ =>
    unfold blocks
    split
    · exact Nat.le_refl 1
    · exact Nat.le_trans h₁ (Nat.le_add_right ..)

theorem colour_sides {p : Option Nat} {l r : Tr Bool} {v : Bool} (h : colour (.node p l r) = some v) :
    colour l = some v ∧ colour r = some v := by
  unfold colour at h
  split at h
  · rename_i e; exact ⟨h, e ▸ h⟩
  · exact nomatch h

theorem colour_mem {t : Tr Bool} {v : Bool} (h : colour t = some v) : ∀ x, t.Mem x → x = v := by
  induction t with
  | leaf y => intro x hx; cases hx; injection h
  | node p l r h₁ h₂ => exact fun x hx => hx.elim (h₁ (colour_sides h).1 x) (h₂ (colour_sides h).2 x)

theorem colour_all {t : Tr Bool} {v : Bool} (h : ∀ x, t.Mem x → x = v) : colour t = some v := by
  induction t with
  | leaf y => exact congrArg some (h y rfl)
  | node p l r h₁ h₂ =>
    unfold colour
    rw [h₁ fun x hx => h x (.inl hx), h₂ fun x hx => h x (.inr hx)]
    exact ite_eq_left rfl

variable {β : Type} {c : β → Bool} {f : β → Tr Bool}

/-- What is below a leaf and has its value changes nothing. -/
theorem colour_bind : ∀ {t : Tr β}, (∀ y, t.Mem y → ∀ x, (f y).Mem x → x = c y) →
    colour (t.bind f) = colour (t.map c) ∧ blocks (t.bind f) = blocks (t.map c)
  | .leaf y, h => by
    have e := colour_all (h y rfl)
    exact ⟨e, blocks_one e⟩
  | .node p l r, h => by
    obtain ⟨a, a'⟩ := colour_bind (t := l) fun y hy => h y (.inl hy)
    obtain ⟨b, b'⟩ := colour_bind (t := r) fun y hy => h y (.inr hy)
    have e : colour ((Tr.node p l r).bind f) = colour ((Tr.node p l r).map c) := by
      show (if colour (l.bind f) = colour (r.bind f) then colour (l.bind f) else none) =
        if colour (l.map c) = colour (r.map c) then colour (l.map c) else none
      rw [a, b]
    refine ⟨e, ?_⟩
    show (if (colour ((Tr.node p l r).bind f)).isSome then _ else blocks (l.bind f) + blocks (r.bind f)) =
      if (colour ((Tr.node p l r).map c)).isSome then _ else blocks (l.map c) + blocks (r.map c)
    rw [e, a', b']

theorem blocks_in : ∀ {t u : Tr β}, In t u → blocks (t.map c) ≤ blocks (u.map c) ∧
    (colour (u.map c) = none → t = u ∨ blocks (t.map c) < blocks (u.map c))
  | t, .leaf y, h => by
    cases (show t = .leaf y from h)
    exact ⟨Nat.le_refl _, fun _ => .inl rfl⟩
  | t, .node p l r, h => by
    have part : ∀ {v}, colour ((Tr.node p l r).map c) = some v → colour (t.map c) = some v := fun {v} hv => by
      have all := colour_mem hv
      have sub : ∀ {u : Tr β}, In t u → ∀ x, t.Mem x → u.Mem x := by
        intro u
        induction u with
        | leaf _ => intro h x hx; rw [show t = _ from h] at hx; exact hx
        | node _ _ _ h₁ h₂ =>
          intro h x hx
          rcases h with h | h | h
          · rw [h] at hx; exact hx
          · exact .inl (h₁ h x hx)
          · exact .inr (h₂ h x hx)
      refine colour_all fun x hx => all x ?_
      obtain ⟨y, hy, e⟩ := mem_map.mp hx
      exact mem_map.mpr ⟨y, sub h y hy, e⟩
    cases e : colour ((Tr.node p l r).map c) with
    | some v =>
      rw [blocks_one e, blocks_one (part e)]
      exact ⟨Nat.le_refl _, fun h => nomatch h⟩
    | none =>
      have n : blocks ((Tr.node p l r).map c) = blocks (l.map c) + blocks (r.map c) := by
        show (if (colour ((Tr.node p l r).map c)).isSome then _ else _) = _
        rw [e]; rfl
      have a := blocks_pos (l.map c)
      have b := blocks_pos (r.map c)
      rcases h with h | h | h
      · rw [h]; exact ⟨Nat.le_refl _, fun _ => .inl rfl⟩
      · have := (blocks_in h).1
        exact ⟨by omega, fun _ => .inr (by omega)⟩
      · have := (blocks_in h).1
        exact ⟨by omega, fun _ => .inr (by omega)⟩

/-! ## Both values, in one order -/

/-- The values of `x₂` as a client sees them after `x₁`, and before it. -/
def after₁ (W : World S) (s : S) : Tr Bool := (W.ask false s).bind fun z => (W.ask true z.2).map Prod.fst
def before₁ (W : World S) (s : S) : Tr Bool := (W.ask true s).bind fun t => (W.ask false t.2).map fun _ => t.1

/-- **`x₂` can show both values, and shows them in the same tree if `x₁` is read first.** -/
structure Firm (W : World S) (s : S) : Prop where
  both : colour ((W.ask true s).map Prod.fst) = none
  order : after₁ W s = before₁ W s

def third : List Bool → Bool
  | [_, _, w] => w
  | _ => false

theorem rest_third (x : Bool × S) : (rest W x).map third = after₁ W x.2 := by
  unfold rest after₁ map
  rw [bind_bind, bind_bind]
  refine bind_congr fun z _ => ?_
  rw [bind_bind]
  exact bind_congr fun _ _ => rfl

theorem after_kn {w : Bool} {t : S} (h : Kn W true w t) : ∀ x, (after₁ W t).Mem x → x = w := by
  intro x hx
  obtain ⟨z, hz, hx⟩ := mem_bind.mp hx
  obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
  rw [(h.keep hz).only hy]

theorem enough_firm (h : Firm W s) : Enough W s R R' := by
  intro b D k w
  have two : after₁ W s = D.bind fun y => after₁ W y.2 := by
    have := congrArg (Tr.map third) k.rests
    rw [rest_third] at this
    exact this.trans ((bind_bind _ _ _).trans (bind_congr fun y _ => rest_third y))
  have start := colour_bind (t := W.ask true s) (c := Prod.fst) (f := fun t => (W.ask false t.2).map fun _ => t.1)
    fun y _ x hx => by obtain ⟨_, _, e⟩ := mem_map.mp hx; exact e
  rw [show (W.ask true s).bind _ = after₁ W s from h.order.symm] at start
  have none_ : colour (after₁ W s) = none := start.1.trans h.both
  rcases k.behind with ⟨v, mono⟩ | ⟨t, f, i, e, val⟩
  · have := colour_all (t := after₁ W s) (v := v) fun x hx => by
      rw [two] at hx
      obtain ⟨y, hy, hx⟩ := mem_bind.mp hx
      exact after_kn (mono y hy) x hx
    exact nomatch none_.symm.trans this
  have same := colour_bind (t := t) (c := Prod.fst) (f := fun y => (f y).bind fun z => after₁ W z.2)
    fun y hy x hx => by
      obtain ⟨z, hz, hx⟩ := mem_bind.mp hx
      exact after_kn (val y hy z hz) x hx
  rw [← bind_bind, ← e, ← two] at same
  rcases (blocks_in (c := Prod.fst) i).2 h.both with rfl | less
  · rw [cnt_start_sum, e, sum_bind]
    refine sum_le fun y hy => ?_
    have ky := kn_of_mem hy
    by_cases e : y.1 = w
    · subst e
      rw [cnt_kn ky, sum_congr (g := fun _ => 1) fun z hz => cnt_kn (val y hy z hz)]
      exact size_pos _
    · rw [cnt_other ky e]; exact Nat.zero_le _
  · rw [← start.2, ← same.2] at less
    exact absurd less (Nat.lt_irrefl _)

end Cleap.Trace.Obs.FieldsEnv.Nine
