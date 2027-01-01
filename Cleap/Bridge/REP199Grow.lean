import Cleap.Bridge.REP189Level

/-!
# Cleap.Bridge.REP199Grow: a tree from the numbers of its choices (step REP199)

Brief REP199 of the work packages after #1570 (#1635); doc/DESIGN.md D24, D33, Q22. A balanced tree can have many
thousands of ends. Its weights only depend on how many choices it has at each place, so a small table stands for it. This
module proves that such a table has a tree, without writing the tree down.

* `ends i j t`: how many ends of `t` lie behind `i` sides 0 and `j` sides 1. A table `N` says the same of the choices.
* `Fits [1] N`: no place has more choices than ways to it. `spare [1] N`: the ways that are left, which are the ends.
* **`of_table`**: such a table has a tree, with the weight `ev₂ (spare [1] N)` and at least these ends.
* **`graft`**: any tree can take the place of one end. `Same₂`: equal polynomials in the two weights, by a finite check.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Nine

open Tr

variable {β : Type}

/-! ## Polynomials in both weights -/

/-- A row for each power of the first weight. -/
abbrev Pol₂ := List Pol

def ev₂ : Pol₂ → Nat → Nat → Nat
  | [], _, _ => 0
  | r :: P, x, y => ev r y + x * ev₂ P x y

def add₂ : Pol₂ → Pol₂ → Pol₂
  | [], Q => Q
  | P, [] => P
  | r :: P, r' :: Q => add r r' :: add₂ P Q

def mul₂ : Pol₂ → Pol₂ → Pol₂
  | [], _ => []
  | r :: P, Q => add₂ (Q.map (mul r)) ([] :: mul₂ P Q)

/-- One term. -/
def term (i j : Nat) : Pol₂ := List.replicate i [] ++ [List.replicate j 0 ++ [1]]

section Values

variable (x y : Nat)

theorem ev_add₂ : ∀ P Q : Pol₂, ev₂ (add₂ P Q) x y = ev₂ P x y + ev₂ Q x y
  | [], _ => (Nat.zero_add _).symm
  | _ :: _, [] => rfl
  | r :: P, r' :: Q => by
    show ev (add r r') y + x * ev₂ (add₂ P Q) x y = (ev r y + _) + (ev r' y + _)
    rw [ev_add, ev_add₂ P Q, Nat.mul_add]
    exact Nat.add_add_add_comm ..

theorem ev_scale₂ (r : Pol) : ∀ Q : Pol₂, ev₂ (Q.map (mul r)) x y = ev r y * ev₂ Q x y
  | [] => rfl
  | r' :: Q => by
    show ev (mul r r') y + x * ev₂ (Q.map (mul r)) x y = ev r y * (ev r' y + x * ev₂ Q x y)
    rw [ev_mul, ev_scale₂ r Q, Nat.mul_add, Nat.mul_left_comm]

theorem ev_mul₂ : ∀ P Q : Pol₂, ev₂ (mul₂ P Q) x y = ev₂ P x y * ev₂ Q x y
  | [], _ => (Nat.zero_mul _).symm
  | r :: P, Q => by
    show ev₂ (add₂ _ ([] :: mul₂ P Q)) x y = (ev r y + x * ev₂ P x y) * ev₂ Q x y
    rw [ev_add₂, ev_scale₂, Nat.add_mul, Nat.mul_assoc, ← ev_mul₂ P Q]
    show _ + (0 + _) = _
    rw [Nat.zero_add]

theorem ev_low : ∀ j, ev (List.replicate j 0 ++ [1]) y = y ^ j
  | 0 => rfl
  | j + 1 => by
    show 0 + y * ev (List.replicate j 0 ++ [1]) y = _
    rw [ev_low j, Nat.zero_add, Nat.pow_succ']

theorem ev_term (j : Nat) : ∀ i, ev₂ (term i j) x y = x ^ i * y ^ j
  | 0 => by
    show ev _ y + x * 0 = _
    rw [ev_low, Nat.mul_zero, Nat.pow_zero, Nat.one_mul]; rfl
  | i + 1 => by
    show 0 + x * ev₂ (term i j) x y = _
    rw [ev_term j i, Nat.zero_add, Nat.pow_succ', Nat.mul_assoc]

end Values

/-- Nothing but zeros. -/
def None₁ : Pol → Prop
  | [] => True
  | a :: r => a = 0 ∧ None₁ r

def Same₁ : Pol → Pol → Prop
  | [], r => None₁ r
  | r, [] => None₁ r
  | a :: r, b :: r' => a = b ∧ Same₁ r r'

def None₂ : Pol₂ → Prop
  | [] => True
  | r :: P => None₁ r ∧ None₂ P

/-- **The same polynomial**, whatever zeros the tables have at their ends. -/
def Same₂ : Pol₂ → Pol₂ → Prop
  | [], P => None₂ P
  | P, [] => None₂ P
  | r :: P, r' :: Q => Same₁ r r' ∧ Same₂ P Q

instance decNone₁ : ∀ r, Decidable (None₁ r)
  | [] => .isTrue trivial
  | _ :: r => have := decNone₁ r; inferInstanceAs (Decidable (_ ∧ _))
instance decNone₂ : ∀ P, Decidable (None₂ P)
  | [] => .isTrue trivial
  | _ :: P => have := decNone₂ P; inferInstanceAs (Decidable (_ ∧ _))
instance decSame₁ : ∀ r r', Decidable (Same₁ r r')
  | [], r => inferInstanceAs (Decidable (None₁ r))
  | a :: r, [] => inferInstanceAs (Decidable (None₁ (a :: r)))
  | _ :: r, _ :: r' => have := decSame₁ r r'; inferInstanceAs (Decidable (_ ∧ _))
instance decSame₂ : ∀ P Q, Decidable (Same₂ P Q)
  | [], P => inferInstanceAs (Decidable (None₂ P))
  | r :: P, [] => inferInstanceAs (Decidable (None₂ (r :: P)))
  | _ :: P, _ :: Q => have := decSame₂ P Q; inferInstanceAs (Decidable (_ ∧ _))

theorem None₁.ev (y : Nat) : ∀ {r}, None₁ r → Nine.ev r y = 0
  | [], _ => rfl
  | _ :: r, ⟨e, h⟩ => by show _ + y * Nine.ev r y = 0; rw [e, h.ev y, Nat.mul_zero]

theorem Same₁.ev (y : Nat) : ∀ {r r'}, Same₁ r r' → Nine.ev r y = Nine.ev r' y
  | [], _, h => (None₁.ev y h).symm
  | _ :: _, [], h => None₁.ev y h
  | _ :: r, _ :: r', ⟨e, h⟩ => by show _ + y * Nine.ev r y = _ + y * Nine.ev r' y; rw [e, h.ev y]

theorem None₂.ev (x y : Nat) : ∀ {P}, None₂ P → ev₂ P x y = 0
  | [], _ => rfl
  | r :: P, ⟨e, h⟩ => by show Nine.ev r y + x * ev₂ P x y = 0; rw [e.ev y, h.ev x y, Nat.mul_zero]

theorem Same₂.ev (x y : Nat) : ∀ {P Q}, Same₂ P Q → ev₂ P x y = ev₂ Q x y
  | [], _, h => (None₂.ev x y h).symm
  | _ :: _, [], h => None₂.ev x y h
  | r :: P, r' :: Q, ⟨e, h⟩ => by
    show Nine.ev r y + x * ev₂ P x y = Nine.ev r' y + x * ev₂ Q x y
    rw [e.ev y, h.ev x y]

/-- The weights of a tree as a polynomial, with the count `f` for each end. -/
def poly (f : β → Nat) : Tr β → Pol₂
  | .leaf y => [[f y]]
  | .node _ l r => add₂ ([] :: poly f l) ((poly f r).map (0 :: ·))

theorem ev_right (x y : Nat) : ∀ P : Pol₂, ev₂ (P.map (0 :: ·)) x y = y * ev₂ P x y
  | [] => rfl
  | r :: P => by
    show (0 + y * ev r y) + x * ev₂ (P.map (0 :: ·)) x y = y * (ev r y + x * ev₂ P x y)
    rw [ev_right x y P, Nat.zero_add, Nat.mul_add, Nat.mul_left_comm]

theorem ev_poly (f : β → Nat) (p : Nat × Nat) : ∀ t : Tr β, ev₂ (poly f t) (p.1 + 1) (p.2 + 1) = wsum (heavy p) f t
  | .leaf y => by
    show f y + (p.2 + 1) * 0 + (p.1 + 1) * 0 = f y
    rw [Nat.mul_zero, Nat.mul_zero]; rfl
  | .node _ l r => by
    show ev₂ (add₂ _ _) _ _ = (p.1 + 1) * wsum _ f l + (p.2 + 1) * wsum _ f r
    rw [ev_add₂, ev_right, ev_poly f p r, ← ev_poly f p l]
    show 0 + _ + _ = _
    rw [Nat.zero_add]

/-! ## Ends at a place -/

/-- The weight of a place. -/
def at_ (p : Nat × Nat) (i j : Nat) : Nat := (p.1 + 1) ^ i * (p.2 + 1) ^ j

/-- The ends behind `i` sides 0 and `j` sides 1. -/
def ends (i j : Nat) : Tr β → Nat
  | .leaf _ => if i = 0 ∧ j = 0 then 1 else 0
  | .node _ l r => (match i with | 0 => 0 | i + 1 => ends i j l) + (match j with | 0 => 0 | j + 1 => ends i j r)

/-- The same for a tree at the place `(i, j)`. -/
def under (i j : Nat) (r : Tr β) (i' j' : Nat) : Nat := if i ≤ i' ∧ j ≤ j' then ends (i' - i) (j' - j) r else 0

theorem at_left (p : Nat × Nat) (i j : Nat) : at_ p (i + 1) j = (p.1 + 1) * at_ p i j := by
  unfold at_; rw [Nat.pow_succ', Nat.mul_assoc]
theorem at_right (p : Nat × Nat) (i j : Nat) : at_ p i (j + 1) = (p.2 + 1) * at_ p i j := by
  unfold at_; rw [Nat.pow_succ', Nat.mul_left_comm]

theorem under_left (i j : Nat) (r : Tr β) (i' j' : Nat) : under (i + 1) j r i' j' =
    match i' with | 0 => 0 | i' + 1 => under i j r i' j' := by
  cases i' with
  | zero => exact ite_eq_right fun h => absurd h.1 (Nat.not_succ_le_zero _)
  | succ n => unfold under; simp only [Nat.add_le_add_iff_right, Nat.add_sub_add_right]

theorem under_right (i j : Nat) (r : Tr β) (i' j' : Nat) : under i (j + 1) r i' j' =
    match j' with | 0 => 0 | j' + 1 => under i j r i' j' := by
  cases j' with
  | zero => exact ite_eq_right fun h => absurd h.2 (Nat.not_succ_le_zero _)
  | succ n => unfold under; simp only [Nat.add_le_add_iff_right, Nat.add_sub_add_right]

/-- The place itself, once. -/
def here (i j i' j' : Nat) : Nat := if i' = i ∧ j' = j then 1 else 0

theorem here_left (i j i' j' : Nat) : here (i + 1) j i' j' = match i' with | 0 => 0 | i' + 1 => here i j i' j' := by
  cases i' with
  | zero => exact ite_eq_right fun h => nomatch h.1
  | succ n => unfold here; simp only [Nat.add_right_cancel_iff]
theorem here_right (i j i' j' : Nat) : here i (j + 1) i' j' = match j' with | 0 => 0 | j' + 1 => here i j i' j' := by
  cases j' with
  | zero => exact ite_eq_right fun h => nomatch h.2
  | succ n => unfold here; simp only [Nat.add_right_cancel_iff]

/-- **Any tree can take the place of one end.** The weights and the ends are what they have to be. -/
theorem graft {a : β} (r : Tr β) : ∀ (t : Tr β) (i j : Nat), (∀ y, t.Mem y → y = a) → 1 ≤ ends i j t →
    ∃ t', In r t' ∧ (∀ y, t'.Mem y → y = a ∨ r.Mem y) ∧
      (∀ p f, wsum (heavy p) f t' + at_ p i j * f a = wsum (heavy p) f t + at_ p i j * wsum (heavy p) f r) ∧
      ∀ i' j', ends i' j' t' + here i j i' j' = ends i' j' t + under i j r i' j'
  | .leaf y, i, j, one, e => by
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := Decidable.byContradiction fun n => by
      rw [show ends i j (.leaf y) = 0 from ite_eq_right n] at e; exact absurd e (Nat.not_succ_le_zero _)
    obtain rfl := one y rfl
    refine ⟨r, in_self r, fun z hz => .inr hz, fun p f => ?_, fun i' j' => ?_⟩
    · have : at_ p 0 0 = 1 := rfl
      rw [this, Nat.one_mul, Nat.one_mul]
      exact Nat.add_comm ..
    · show _ + (if _ then 1 else 0) = (if _ then 1 else 0) + if _ then _ else _
      rw [ite_eq_left (c := 0 ≤ i' ∧ 0 ≤ j') ⟨Nat.zero_le _, Nat.zero_le _⟩]
      exact Nat.add_comm ..
  | .node o l r', i, j, one, e => by
    have way : (∃ k, i = k + 1 ∧ 1 ≤ ends k j l) ∨ ∃ k, j = k + 1 ∧ 1 ≤ ends i k r' := by
      cases i with
      | zero => cases j with
        | zero => exact absurd e (Nat.not_succ_le_zero _)
        | succ j => exact .inr ⟨j, rfl, by have : 1 ≤ 0 + ends 0 j r' := e; omega⟩
      | succ i => cases j with
        | zero => exact .inl ⟨i, rfl, e⟩
        | succ j =>
          have : 1 ≤ ends i (j + 1) l + ends (i + 1) j r' := e
          by_cases h : 1 ≤ ends i (j + 1) l
          · exact .inl ⟨i, rfl, h⟩
          · exact .inr ⟨j, rfl, by omega⟩
    rcases way with ⟨k, rfl, h⟩ | ⟨k, rfl, h⟩
    · obtain ⟨t, i₁, m, w, c⟩ := graft r l k j (fun y hy => one y (.inl hy)) h
      refine ⟨.node o t r', .inr (.inl i₁), fun y hy => hy.elim (m y) fun hy => .inl (one y (.inr hy)), fun p f => ?_,
        fun i' j' => ?_⟩
      · show (p.1 + 1) * wsum _ f t + (p.2 + 1) * wsum _ f r' + _ = (p.1 + 1) * wsum _ f l + (p.2 + 1) * wsum _ f r' + _
        have := congrArg ((p.1 + 1) * ·) (w p f)
        simp only [Nat.mul_add, ← Nat.mul_assoc] at this
        rw [at_left]
        omega
      · rw [here_left, under_left]
        cases i' with
        | zero => rfl
        | succ n =>
          show ends n j' t + _ + here k j n j' = ends n j' l + _ + under k j r n j'
          have := c n j'
          omega
    · obtain ⟨t, i₁, m, w, c⟩ := graft r r' i k (fun y hy => one y (.inr hy)) h
      refine ⟨.node o l t, .inr (.inr i₁), fun y hy => hy.elim (fun hy => .inl (one y (.inl hy))) (m y), fun p f => ?_,
        fun i' j' => ?_⟩
      · show (p.1 + 1) * wsum _ f l + (p.2 + 1) * wsum _ f t + _ = (p.1 + 1) * wsum _ f l + (p.2 + 1) * wsum _ f r' + _
        have := congrArg ((p.2 + 1) * ·) (w p f)
        simp only [Nat.mul_add, ← Nat.mul_assoc] at this
        rw [at_right]
        omega
      · rw [here_right, under_right]
        cases j' with
        | zero => rfl
        | succ n =>
          show _ + ends i' n t + here i k i' n = _ + ends i' n r' + under i k r i' n
          have := c i' n
          omega

/-! ## Choices at a place -/

/-- What the tree `t'` has more than `t`: `n` choices at the place `(i, j)`. -/
structure Grown (a : β) (i j n : Nat) (t t' : Tr β) : Prop where
  only : ∀ y, t'.Mem y → y = a
  size : ∀ p, wsize (heavy p) t' + at_ p i j * n = wsize (heavy p) t + at_ p i j * (n * (p.1 + 1 + (p.2 + 1)))
  this : ends i j t ≤ ends i j t' + n
  left : ends (i + 1) j t + n ≤ ends (i + 1) j t'
  right : ends i (j + 1) t + n ≤ ends i (j + 1) t'
  other : ∀ i' j', ¬ (i' = i ∧ j' = j) → ends i' j' t ≤ ends i' j' t'

theorem grown {a : β} {i j : Nat} : ∀ (n : Nat) (t : Tr β), (∀ y, t.Mem y → y = a) → n ≤ ends i j t →
    ∃ t', Grown a i j n t t'
  | 0, t, one, _ => ⟨t, one, fun p => by rw [Nat.zero_mul], Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
      fun _ _ _ => Nat.le_refl _⟩
  | n + 1, t, one, e => by
    obtain ⟨u, h⟩ := grown n t one (Nat.le_of_succ_le e)
    obtain ⟨t', _, m, w, c⟩ := graft (.node none (.leaf a) (.leaf a)) u i j h.only (by have := h.this; omega)
    have l : under i j (Tr.node none (Tr.leaf a) (Tr.leaf a)) (i + 1) j = 1 := by
      unfold under
      rw [ite_eq_left ⟨Nat.le_succ i, Nat.le_refl j⟩, Nat.add_sub_cancel_left, Nat.sub_self]; rfl
    have r : under i j (Tr.node none (Tr.leaf a) (Tr.leaf a)) i (j + 1) = 1 := by
      unfold under
      rw [ite_eq_left ⟨Nat.le_refl i, Nat.le_succ j⟩, Nat.add_sub_cancel_left, Nat.sub_self]; rfl
    have hl : here i j (i + 1) j = 0 := ite_eq_right fun h => Nat.succ_ne_self i h.1
    have hr : here i j i (j + 1) = 0 := ite_eq_right fun h => Nat.succ_ne_self j h.2
    refine ⟨t', fun y hy => (m y hy).elim id fun h => h.elim id id, fun p => ?_, ?_, ?_, ?_, fun i' j' ne => ?_⟩
    · have a₁ := h.size p
      have a₂ := w p fun _ => 1
      change wsize _ t' + at_ p i j * 1 = wsize _ u + at_ p i j * ((p.1 + 1) * 1 + (p.2 + 1) * 1) at a₂
      rw [Nat.mul_one, Nat.mul_one, Nat.mul_one] at a₂
      rw [Nat.succ_mul, Nat.mul_succ, Nat.mul_add]
      omega
    · have a₁ := h.this
      have a₂ := c i j
      rw [show here i j i j = 1 from ite_eq_left ⟨rfl, rfl⟩] at a₂
      omega
    · have a₁ := h.left
      have a₂ := c (i + 1) j
      rw [l, hl] at a₂
      omega
    · have a₁ := h.right
      have a₂ := c i (j + 1)
      rw [r, hr] at a₂
      omega
    · have a₁ := h.other i' j' ne
      have a₂ := c i' j'
      rw [show here i j i' j' = 0 from ite_eq_right ne] at a₂
      omega

/-! ## Tables -/

/-- No place of a row has more choices than ways: `above` from the row before, and `n` from the place before. -/
def Fits₁ : Pol → Nat → Pol → Prop
  | _, _, [] => True
  | above, n, m :: r => m ≤ above.headD 0 + n ∧ Fits₁ above.tail m r

/-- **No place has more choices than ways to it.** The first row has one way from outside, `[1]`. -/
def Fits : Pol → Pol₂ → Prop
  | _, [] => True
  | above, r :: N => Fits₁ above 0 r ∧ Fits r N

instance decFits₁ : ∀ above n r, Decidable (Fits₁ above n r)
  | _, _, [] => .isTrue trivial
  | above, _, m :: r => have := decFits₁ above.tail m r; inferInstanceAs (Decidable (_ ∧ _))
instance decFits : ∀ above N, Decidable (Fits above N)
  | _, [] => .isTrue trivial
  | _, r :: N => have := decFits r N; inferInstanceAs (Decidable (_ ∧ _))

/-- The ways of a row that end. -/
def spare₁ : Pol → Nat → Pol → Pol
  | above, n, [] => (above.headD 0 + n) :: above.tail
  | above, n, m :: r => (above.headD 0 + n - m) :: spare₁ above.tail m r

/-- **The ends**: the ways without a choice. -/
def spare : Pol → Pol₂ → Pol₂
  | above, [] => [above]
  | above, r :: N => spare₁ above 0 r :: spare r N

theorem spare₁_ev (y : Nat) : ∀ {above n r}, Fits₁ above n r →
    ev (spare₁ above n r) y + ev r y = n + ev above y + y * ev r y
  | above, n, [], _ => by
    show above.headD 0 + n + y * ev above.tail y + 0 = n + ev above y + y * 0
    rw [ev_head above y, Nat.mul_zero]
    omega
  | above, n, m :: r, ⟨le, h⟩ => by
    show above.headD 0 + n - m + y * ev (spare₁ above.tail m r) y + (m + y * ev r y) =
      n + ev above y + y * (m + y * ev r y)
    have e := congrArg (y * ·) (spare₁_ev y h)
    simp only [Nat.mul_add] at e ⊢
    rw [ev_head above y]
    omega

theorem spare_ev (x y : Nat) : ∀ {above N}, Fits above N →
    ev₂ (spare above N) x y + ev₂ N x y = ev above y + ev₂ N x y * (x + y)
  | above, [], _ => by
    show ev above y + x * 0 + 0 = _ + 0 * _
    rw [Nat.mul_zero, Nat.zero_mul]
  | above, r :: N, ⟨h, h'⟩ => by
    show ev (spare₁ above 0 r) y + x * ev₂ (spare r N) x y + (ev r y + x * ev₂ N x y) =
      ev above y + (ev r y + x * ev₂ N x y) * (x + y)
    have e := congrArg (x * ·) (spare_ev x y h')
    have e' := spare₁_ev y h
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc] at e ⊢
    rw [Nat.mul_comm (ev r y) x, Nat.mul_comm (ev r y) y]
    omega

/-- A row of choices, from the place `j` on. -/
theorem row {a : β} {i : Nat} : ∀ (r : Pol) (above : Pol) (n j : Nat) (t : Tr β), (∀ y, t.Mem y → y = a) →
    Fits₁ above n r → above.headD 0 + n ≤ ends i j t → (∀ l, above.tail.getD l 0 ≤ ends i (j + 1 + l) t) →
    ∃ t', (∀ y, t'.Mem y → y = a) ∧
      (∀ p, wsize (heavy p) t' + at_ p i j * ev r (p.2 + 1) =
        wsize (heavy p) t + at_ p i j * (ev r (p.2 + 1) * (p.1 + 1 + (p.2 + 1)))) ∧
      (∀ l, r.getD l 0 ≤ ends (i + 1) (j + l) t') ∧ (∀ l, (spare₁ above n r).getD l 0 ≤ ends i (j + l) t') ∧
      ∀ i' j', ¬ (i' = i ∧ j ≤ j') → ends i' j' t ≤ ends i' j' t'
  | [], above, n, j, t, one, _, e, e' => ⟨t, one, fun p => by
      show _ + _ * 0 = _ + _ * (0 * _)
      rw [Nat.zero_mul], fun _ => Nat.zero_le _, fun l => by
        cases l with
        | zero => exact e
        | succ l => exact Nat.le_trans (e' l) (Nat.le_of_eq (by rw [Nat.add_assoc, Nat.add_comm 1])),
      fun _ _ _ => Nat.le_refl _⟩
  | m :: r, above, n, j, t, one, ⟨le, h⟩, e, e' => by
    obtain ⟨u, g⟩ := grown m t one (Nat.le_trans le e)
    obtain ⟨t', one', w, c, c', o⟩ := row (i := i) r above.tail m (j + 1) u g.only h (by
        have := g.right
        have x := e' 0
        have : above.tail.getD 0 0 = above.tail.headD 0 := by cases above.tail <;> rfl
        rw [Nat.add_zero] at x
        omega) fun l => by
        have x := e' (l + 1)
        have y := g.other i (j + 1 + 1 + l) fun h => by omega
        have : above.tail.getD (l + 1) 0 = above.tail.tail.getD l 0 := by cases above.tail <;> rfl
        rw [show j + 1 + (l + 1) = j + 1 + 1 + l by omega] at x
        omega
    refine ⟨t', one', fun p => ?_, fun l => ?_, fun l => ?_, fun i' j' ne => ?_⟩
    · have a₁ := g.size p
      have a₂ := w p
      show _ + _ * (m + (p.2 + 1) * ev r (p.2 + 1)) = _ + _ * ((m + (p.2 + 1) * ev r (p.2 + 1)) * _)
      rw [at_right, Nat.mul_right_comm, Nat.mul_right_comm (p.2 + 1)] at a₂
      rw [Nat.mul_comm (p.2 + 1) (at_ p i j)] at a₂
      have b₁ : at_ p i j * ((p.2 + 1) * ev r (p.2 + 1)) = (p.2 + 1) * ev r (p.2 + 1) * at_ p i j := Nat.mul_comm ..
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at a₁ a₂ ⊢
      omega
    · cases l with
      | zero =>
        have x := g.left
        have y := o (i + 1) j fun h => Nat.succ_ne_self i h.1
        show m ≤ ends (i + 1) j t'
        omega
      | succ l =>
        have := c l
        rw [show j + 1 + l = j + (l + 1) by omega] at this
        exact this
    · cases l with
      | zero =>
        have x := g.this
        have y := o i j fun h => by omega
        show above.headD 0 + n - m ≤ ends i j t'
        omega
      | succ l =>
        have := c' l
        rw [show j + 1 + l = j + (l + 1) by omega] at this
        exact this
    · exact Nat.le_trans (g.other i' j' fun h => ne ⟨h.1, by omega⟩) (o i' j' fun h => ne ⟨h.1, by omega⟩)

theorem rows {a : β} : ∀ (N : Pol₂) (above : Pol) (i : Nat) (t : Tr β), (∀ y, t.Mem y → y = a) → Fits above N →
    (∀ l, above.getD l 0 ≤ ends i l t) →
    ∃ t', (∀ y, t'.Mem y → y = a) ∧
      (∀ p, wsize (heavy p) t' + at_ p i 0 * ev₂ N (p.1 + 1) (p.2 + 1) =
        wsize (heavy p) t + at_ p i 0 * (ev₂ N (p.1 + 1) (p.2 + 1) * (p.1 + 1 + (p.2 + 1)))) ∧
      (∀ k l, ((spare above N).getD k []).getD l 0 ≤ ends (i + k) l t') ∧
      ∀ i' j', i' < i → ends i' j' t ≤ ends i' j' t'
  | [], above, i, t, one, _, e => ⟨t, one, fun p => by
      show _ + _ * 0 = _ + _ * (0 * _)
      rw [Nat.zero_mul], fun k l => by
        cases k with
        | zero => exact e l
        | succ k => exact Nat.zero_le _, fun _ _ _ => Nat.le_refl _⟩
  | r :: N, above, i, t, one, ⟨h, h'⟩, e => by
    obtain ⟨u, one', w, c, c', o⟩ := row r above 0 0 t one h
      (Nat.le_trans (Nat.le_of_eq (by cases above <;> rfl)) (e 0)) fun l => by
        have := e (l + 1)
        have x : above.getD (l + 1) 0 = above.tail.getD l 0 := by cases above <;> rfl
        rw [show 0 + 1 + l = l + 1 by omega]
        omega
    obtain ⟨t', one'', w', d, o'⟩ := rows N r (i + 1) u one' h' fun l => by
      have := c l
      rw [Nat.zero_add] at this
      exact this
    refine ⟨t', one'', fun p => ?_, fun k l => ?_, fun i' j' lt => ?_⟩
    · have a₁ := w p
      have a₂ := w' p
      show _ + _ * (ev r (p.2 + 1) + (p.1 + 1) * ev₂ N _ _) = _ + _ * ((ev r (p.2 + 1) + (p.1 + 1) * ev₂ N _ _) * _)
      rw [at_left] at a₂
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] at a₁ a₂ ⊢
      omega
    · cases k with
      | zero =>
        have x := c' l
        have y := o' i (0 + l) (Nat.lt_succ_self i)
        rw [Nat.zero_add] at x y
        exact Nat.le_trans x y
      | succ k =>
        have := d k l
        rw [show i + 1 + k = i + (k + 1) by omega] at this
        exact this
    · exact Nat.le_trans (o i' j' fun h => by omega) (o' i' j' (Nat.lt_succ_of_lt lt))

/-- **A table that fits has a tree**, with the ends and the weights that the table says. -/
theorem of_table (a : β) {N : Pol₂} (h : Fits [1] N) : ∃ t : Tr β, (∀ y, t.Mem y → y = a) ∧
    (∀ p, wsize (heavy p) t = ev₂ (spare [1] N) (p.1 + 1) (p.2 + 1)) ∧
    ∀ i j, ((spare [1] N).getD i []).getD j 0 ≤ ends i j t := by
  obtain ⟨t, one, w, c, _⟩ := rows N [1] 0 (.leaf a) (fun _ h => h) h fun l => by
    cases l with
    | zero => exact Nat.le_refl 1
    | succ l => exact Nat.zero_le _
  refine ⟨t, one, fun p => ?_, fun i j => ?_⟩
  · have a₁ := w p
    have a₂ := spare_ev (p.1 + 1) (p.2 + 1) h
    have z : at_ p 0 0 = 1 := rfl
    have o : ev [1] (p.2 + 1) = 1 := rfl
    have s : wsize (heavy p) (Tr.leaf a) = 1 := rfl
    rw [z, Nat.one_mul, Nat.one_mul, s] at a₁
    omega
  · have := c i j
    rw [Nat.zero_add] at this
    exact this

/-- The table of choices for the ends `P`: what is left of the ways is a choice. -/
def back₁ : Pol → Nat → Pol → Pol
  | _, _, [] => []
  | above, n, m :: r => let k := above.headD 0 + n - m; k :: back₁ above.tail k r
def back : Pol → Pol₂ → Pol₂
  | _, [] => []
  | above, r :: P => let k := back₁ above 0 r; k :: back k P

end Cleap.Trace.Obs.FieldsEnv.Nine
