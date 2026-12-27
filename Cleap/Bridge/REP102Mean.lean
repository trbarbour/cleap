import Cleap.Bridge.REP86Form

/-!
# Cleap.Bridge.REP102Mean: one of two last orders can always go (step REP102)

doc/TASK-LEAN-AFTER-976.md, "REP102"; doc/DESIGN.md D24, Q22. The environment is known, and all fields but `a` and `b` have been
asked for. Step REP86 left open whether the last order of `a` can be needed because of one state, and that of `b` because of
another one. They can't both be needed.

* `gap p`: a mean over all runs, of how many coins are tossed before the label `p` is fixed. It is a natural number, counted in
  units of `2 ^ -h`; what is said of it holds from some `h` on (`Ev`).
* In a state in which `a` still shows both values after some reading of `b`, compare two means for the value of `a`: `a` is read
  at once, or `b` is read first. **If the first isn't larger, then the last order of `a` can go** (`first_goes`): a toss before
  `a`, or `b` before it, only makes the mean larger. **If it is larger, then the last order of `b` can go** (`second_goes`).
* `closed_goes`: if `a` has one value after each reading of `b`, then its last order says no more than the orders that ask for
  nothing after the result.
* **`one_goes`**: so in each known environment one of the two can go. Which one it is can be computed, and depends on the
  environment only.
-/

namespace Cleap.Trace.Obs.Coins.LastOne

open LastTwo
open Tree (leaf node All)

/-! ## What holds from some number on -/

/-- It holds for all large numbers. -/
def Ev (P : Nat → Prop) : Prop := ∃ n, ∀ h, n ≤ h → P h

section Ev

variable {P Q R : Nat → Prop}

theorem Ev.of (h : ∀ n, P n) : Ev P := ⟨0, fun n _ => h n⟩

theorem Ev.and : Ev P → Ev Q → Ev fun h => P h ∧ Q h := fun ⟨n, hn⟩ ⟨m, hm⟩ =>
  ⟨n + m, fun h hh => ⟨hn h (Nat.le_trans (Nat.le_add_right n m) hh), hm h (Nat.le_trans (Nat.le_add_left m n) hh)⟩⟩

theorem Ev.imp (hp : ∀ h, P h → Q h) : Ev P → Ev Q := fun ⟨n, hn⟩ => ⟨n, fun h hh => hp h (hn h hh)⟩

/-- It is enough to look at the next number. -/
theorem Ev.succ (hp : ∀ h, P h → Q (h + 1)) : Ev P → Ev Q := fun ⟨n, hn⟩ => ⟨n + 1, fun h hh => by
  cases h with
  | zero => exact absurd hh (Nat.not_succ_le_zero n)
  | succ h => exact hp h (hn h (Nat.le_of_succ_le_succ hh))⟩

theorem Ev.elim {C : Prop} (hp : ∀ h, P h → C) : Ev P → C := fun ⟨n, hn⟩ => hp n (hn n (Nat.le_refl n))

end Ev

/-! ## Means -/

section Trees

variable {β γ δ : Type}

instance decAll (p : β → Prop) [DecidablePred p] : (t : Tree β) → Decidable (t.All p)
  | leaf y => inferInstanceAs (Decidable (p y))
  | node t₀ t₁ =>
    have := decAll p t₀
    have := decAll p t₁
    inferInstanceAs (Decidable (_ ∧ _))

instance decSome (p : β → Prop) [DecidablePred p] : (t : Tree β) → Decidable (Some p t)
  | leaf y => inferInstanceAs (Decidable (p y))
  | node t₀ t₁ =>
    have := decSome p t₀
    have := decSome p t₁
    inferInstanceAs (Decidable (_ ∨ _))

instance decConst (p : β → Bool) (t : Tree β) : Decidable (Const p t) :=
  decidable_of_iff ((t.All fun y => p y = false) ∨ t.All fun y => p y = true)
    ⟨fun h => h.elim (⟨_, ·⟩) (⟨_, ·⟩), fun ⟨v, h⟩ => by cases v; exact .inl h; exact .inr h⟩

theorem not_some {p : β → Prop} : ∀ {t : Tree β}, ¬ Some p t → t.All fun y => ¬ p y
  | leaf _, h => h
  | node _ _, h => ⟨not_some fun h' => h (.inl h'), not_some fun h' => h (.inr h')⟩

/-- One result with the property. What holds for all results holds for it. -/
theorem pick {p : β → Prop} : ∀ {t : Tree β}, Some p t →
    ∃ y, p y ∧ ∀ q : β → Prop, t.All q → q y
  | leaf y, h => ⟨y, h, fun _ h => h⟩
  | node _ _, .inl h => let ⟨y, hy, hq⟩ := pick h; ⟨y, hy, fun q h => hq q h.1⟩
  | node _ _, .inr h => let ⟨y, hy, hq⟩ := pick h; ⟨y, hy, fun q h => hq q h.2⟩

def height : Tree β → Nat
  | leaf _ => 0
  | node t₀ t₁ => max (height t₀) (height t₁) + 1

/-- The places down to the depth `h` that `w` counts: `2 ^ h` for the first one, and half as much for each step down. -/
def cost (w : Tree β → Bool) : Nat → Tree β → Nat
  | 0, _ => 0
  | _ + 1, leaf _ => 0
  | h + 1, node t₀ t₁ => (if w (node t₀ t₁) then 2 ^ (h + 1) else 0) + (cost w h t₀ + cost w h t₁)

theorem cost_leaf (w : Tree β → Bool) (y : β) : ∀ h, cost w h (leaf y) = 0
  | 0 => rfl
  | _ + 1 => rfl

theorem cost_double (w : Tree β → Bool) : ∀ {t : Tree β} {h : Nat}, height t ≤ h → cost w (h + 1) t = 2 * cost w h t
  | leaf y, h, _ => by rw [cost_leaf, cost_leaf]
  | node _ _, 0, hh => absurd hh (Nat.not_succ_le_zero _)
  | node t₀ t₁, h + 1, hh => by
    have hh := Nat.le_of_succ_le_succ hh
    have h₀ := cost_double w (Nat.le_trans (Nat.le_max_left _ _) hh)
    have h₁ := cost_double w (Nat.le_trans (Nat.le_max_right _ _) hh)
    show (if w (node t₀ t₁) then 2 ^ (h + 1 + 1) else 0) + (cost w (h + 1) t₀ + cost w (h + 1) t₁) =
      2 * ((if w (node t₀ t₁) then 2 ^ (h + 1) else 0) + (cost w h t₀ + cost w h t₁))
    rw [h₀, h₁, Nat.pow_succ 2 (h + 1)]
    split <;> omega

theorem doubles (w : Tree β → Bool) (t : Tree β) : Ev fun h => cost w (h + 1) t = 2 * cost w h t := ⟨_, fun _ => cost_double w⟩

section Compare

variable {w : Tree β → Bool} {w' : Tree γ → Bool} {t : Tree β} {s : Tree γ} {n : Nat}

/-- To compare two means it is enough to look at one number that isn't below the heights. -/
theorem lt_from (ht : height t ≤ n) (hs : height s ≤ n) (h : cost w n t < cost w' n s) :
    Ev fun h => cost w h t < cost w' h s := ⟨n, fun m hm => by
  induction hm with
  | refl => exact h
  | @step m hm ih =>
    show cost w (m + 1) t < cost w' (m + 1) s
    have ih : cost w m t < cost w' m s := ih
    rw [cost_double w (Nat.le_trans ht hm), cost_double w' (Nat.le_trans hs hm)]
    omega⟩

theorem le_from (ht : height t ≤ n) (hs : height s ≤ n) (h : cost w n t ≤ cost w' n s) :
    Ev fun h => cost w h t ≤ cost w' h s := ⟨n, fun m hm => by
  induction hm with
  | refl => exact h
  | @step m hm ih =>
    show cost w (m + 1) t ≤ cost w' (m + 1) s
    have ih : cost w m t ≤ cost w' m s := ih
    rw [cost_double w (Nat.le_trans ht hm), cost_double w' (Nat.le_trans hs hm)]
    omega⟩

/-- **Two means can be compared.** -/
theorem compare (w : Tree β → Bool) (w' : Tree γ → Bool) (t : Tree β) (s : Tree γ) :
    (Ev fun h => cost w h t ≤ cost w' h s) ∨ Ev fun h => cost w' h s < cost w h t :=
  have ht := Nat.le_max_left (height t) (height s)
  have hs := Nat.le_max_right (height t) (height s)
  (Nat.lt_or_ge (cost w' _ s) (cost w _ t)).elim (fun h => .inr (lt_from hs ht h)) fun h => .inl (le_from ht hs h)

end Compare

/-- How long it takes until the label is fixed. -/
abbrev gap (p : β → Bool) : Nat → Tree β → Nat := cost fun t => decide (¬ Const p t)

variable {p : γ → Bool} {q : β → Bool}

theorem gap_node {p : β → Bool} {t₀ t₁ : Tree β} {h : Nat} : gap p (h + 1) (node t₀ t₁) =
    (if Const p (node t₀ t₁) then 0 else 2 ^ (h + 1)) + (gap p h t₀ + gap p h t₁) := by
  show (if decide (¬ _) = true then _ else _) + _ = _
  by_cases hc : Const p (node t₀ t₁)
  · rw [ite_eq_left hc, ite_eq_right (by rw [decide_eq_true_iff]; exact fun h => h hc)]
  · rw [ite_eq_right hc, ite_eq_left (decide_eq_true hc)]

theorem gap_doubles (p : β → Bool) (t : Tree β) : Ev fun h => gap p (h + 1) t = 2 * gap p h t := doubles _ t

theorem Const.right {p : β → Bool} {t₀ t₁ : Tree β} : Const p (node t₀ t₁) → Const p t₁ := fun ⟨v, h⟩ => ⟨v, h.2⟩

theorem gap_const {p : β → Bool} : ∀ {t : Tree β} {h : Nat}, Const p t → gap p h t = 0
  | _, 0, _ => rfl
  | leaf _, _ + 1, _ => rfl
  | node _ _, _ + 1, hc => by rw [gap_node, ite_eq_left hc, gap_const hc.left, gap_const (Const.right hc)]

/-- What comes after the label is fixed doesn't count. -/
theorem gap_keeps {f : β → Tree γ} : ∀ {t : Tree β} {h : Nat}, Keeps q p t f → gap p h (t.bind f) = gap q h t
  | _, 0, _ => rfl
  | leaf x, h + 1, hf => gap_const ⟨q x, hf⟩
  | node t₀ t₁, h + 1, hf => by
    show gap p (h + 1) (node (t₀.bind f) (t₁.bind f)) = _
    rw [gap_node, gap_node, gap_keeps hf.1, gap_keeps hf.2]
    have := const_bind (t := node t₀ t₁) hf
    by_cases hc : Const q (node t₀ t₁)
    · rw [ite_eq_left hc, ite_eq_left (show Const p (node (t₀.bind f) (t₁.bind f)) from this.mpr hc)]
    · rw [ite_eq_right hc, ite_eq_right (show ¬ Const p (node (t₀.bind f) (t₁.bind f)) from fun h => hc (this.mp h))]

/-- The trees after each result have the same values. -/
abbrev Alike (f : β → Tree γ) (g : β → Tree δ) (p : γ → Bool) (q : δ → Bool) : Prop :=
  ∀ x v, ((f x).All fun y => p y = v) ↔ (g x).All fun y => q y = v

variable {f : β → Tree γ} {g : β → Tree δ} {q : δ → Bool}

theorem Alike.const (hs : Alike f g p q) (t : Tree β) : Const p (t.bind f) ↔ Const q (t.bind g) :=
  exists_congr fun v => all_bind.trans ((All.congr (all_of (fun x => hs x v) t)).trans all_bind.symm)

theorem gap_step (hs : Alike f g p q) {t₀ t₁ : Tree β} {h : Nat} :
    gap p (h + 1) ((node t₀ t₁).bind f) + (gap q h (t₀.bind g) + gap q h (t₁.bind g)) =
      gap q (h + 1) ((node t₀ t₁).bind g) + (gap p h (t₀.bind f) + gap p h (t₁.bind f)) := by
  show gap p (h + 1) (node (t₀.bind f) (t₁.bind f)) + _ = gap q (h + 1) (node (t₀.bind g) (t₁.bind g)) + _
  rw [gap_node, gap_node]
  have := hs.const (node t₀ t₁)
  by_cases hc : Const q (node (t₀.bind g) (t₁.bind g))
  · rw [ite_eq_left hc, ite_eq_left (show Const p (node (t₀.bind f) (t₁.bind f)) from this.mpr hc)]; omega
  · rw [ite_eq_right hc, ite_eq_right (show ¬ Const p (node (t₀.bind f) (t₁.bind f)) from fun h => hc (this.mp h))]; omega

theorem gap_mono (hs : Alike f g p q) : ∀ {t : Tree β}, (t.All fun x => Ev fun h => gap p h (f x) ≤ gap q h (g x)) →
    Ev fun h => gap p h (t.bind f) ≤ gap q h (t.bind g)
  | leaf _, h => h
  | node t₀ t₁, h => ((gap_mono hs h.1).and (gap_mono hs h.2)).succ fun h ih => by
    have := gap_step hs (t₀ := t₀) (t₁ := t₁) (h := h)
    omega

theorem gap_strict (hs : Alike f g p q) : ∀ {t : Tree β}, (t.All fun x => Ev fun h => gap p h (f x) ≤ gap q h (g x)) →
    Some (fun x => Ev fun h => gap p h (f x) < gap q h (g x)) t → Ev fun h => gap p h (t.bind f) < gap q h (t.bind g)
  | leaf _, _, h => h
  | node t₀ t₁, h, .inl h' => ((gap_strict hs h.1 h').and (gap_mono hs h.2)).succ fun h ih => by
    have := gap_step hs (t₀ := t₀) (t₁ := t₁) (h := h)
    omega
  | node t₀ t₁, h, .inr h' => ((gap_mono hs h.1).and (gap_strict hs h.2 h')).succ fun h ih => by
    have := gap_step hs (t₀ := t₀) (t₁ := t₁) (h := h)
    omega

/-- **A coin after a reading isn't worse than one before it.** -/
theorem gap_late {f g : β → Tree γ} {k : β → Tree γ} (hk : ∀ x, k x = node (f x) (g x)) (hs : Alike f g p p) :
    ∀ (t : Tree β) (h : Nat), gap p (h + 1) (t.bind k) ≤ 2 ^ (h + 1) + (gap p h (t.bind f) + gap p h (t.bind g))
  | leaf x, h => by
    show gap p (h + 1) (k x) ≤ _ + (gap p h (f x) + gap p h (g x))
    rw [hk, gap_node]
    have := Nat.two_pow_pos h
    split <;> omega
  | node t₀ t₁, 0 => by
    show gap p 1 (node (t₀.bind k) (t₁.bind k)) ≤ 2 ^ 1 + (0 + 0)
    rw [gap_node]
    show _ + (0 + 0) ≤ _
    split <;> omega
  | node t₀ t₁, h + 1 => by
    have h₀ := gap_late hk hs t₀ h
    have h₁ := gap_late hk hs t₁ h
    have hsk : Alike k f p p := fun x v => by
      rw [hk]; exact ⟨fun h => h.1, fun h => ⟨h, (hs x v).mp h⟩⟩
    have hkf := hsk.const (node t₀ t₁)
    have hfg := hs.const (node t₀ t₁)
    show gap p (h + 1 + 1) (node (t₀.bind k) (t₁.bind k)) ≤ 2 ^ (h + 1 + 1) +
      (gap p (h + 1) (node (t₀.bind f) (t₁.bind f)) + gap p (h + 1) (node (t₀.bind g) (t₁.bind g)))
    by_cases hc : Const p (node (t₀.bind k) (t₁.bind k))
    · rw [gap_const hc]; exact Nat.zero_le _
    · have hf : ¬ Const p (node (t₀.bind f) (t₁.bind f)) := fun h => hc (hkf.mpr h)
      have hg : ¬ Const p (node (t₀.bind g) (t₁.bind g)) := fun h => hf (hfg.mpr h)
      rw [gap_node, gap_node, gap_node, ite_eq_right hc, ite_eq_right hf, ite_eq_right hg]
      omega

/-! ## One field is left -/

variable {mk : Bool → β → γ} {q : β → Bool} {T : Tree β}

theorem keeps₁ (hp : ∀ r x, p (mk r x) = q x) (k₀ : Tree Bool) : Keeps q p T fun x => k₀.bind fun r => leaf (mk r x) :=
  all_of (fun x => all_bind.mpr (all_of (fun r => hp r x) k₀)) T

theorem show₁_leaf (hp : ∀ r x, p (mk r x) = q x) (k₀ : Tree Bool) (h : Nat) :
    gap p h (show₁ mk T (leaf k₀)) = gap q h T := gap_keeps (keeps₁ hp k₀)

theorem show₁_val (hp : ∀ r x, p (mk r x) = q x) {v : Bool} : ∀ k : Tree (Tree Bool),
    ((show₁ mk T k).All fun y => p y = v) ↔ T.All fun x => q x = v
  | leaf k₀ => by
    refine (all_bind (t := T)).trans (All.congr (all_of (fun x => ?_) T))
    exact all_bind.trans ⟨fun h => any (h.imp fun r hr => (hp r x).symm.trans hr), fun h => all_of (fun r => (hp r x).trans h) k₀⟩
  | node k₀ k₁ => ⟨fun h => (show₁_val hp k₀).mp h.1, fun h => ⟨(show₁_val hp k₀).mpr h, (show₁_val hp k₁).mpr h⟩⟩

theorem show₁_const (hp : ∀ r x, p (mk r x) = q x) (k : Tree (Tree Bool)) : Const p (show₁ mk T k) ↔ Const q T :=
  exists_congr fun _ => show₁_val hp k

/-- Coins before the reading make it later. -/
theorem show₁_ge (hp : ∀ r x, p (mk r x) = q x) : ∀ k : Tree (Tree Bool), Ev fun h => gap q h T ≤ gap p h (show₁ mk T k)
  | leaf k₀ => .of fun h => Nat.le_of_eq (show₁_leaf hp k₀ h).symm
  | node k₀ k₁ => ((gap_doubles q T).and ((show₁_ge hp k₀).and (show₁_ge hp k₁))).succ fun h ih => by
    obtain ⟨hd, h₀, h₁⟩ := ih
    show _ ≤ gap p (h + 1) (node (show₁ mk T k₀) (show₁ mk T k₁))
    rw [gap_node]
    omega

theorem show₁_gt (hp : ∀ r x, p (mk r x) = q x) (ho : ¬ Const q T) (k₀ k₁ : Tree (Tree Bool)) :
    Ev fun h => gap q h T < gap p h (show₁ mk T (node k₀ k₁)) :=
  ((gap_doubles q T).and ((show₁_ge (T := T) hp k₀).and (show₁_ge (T := T) hp k₁))).succ fun h ih => by
    obtain ⟨hd, h₀, h₁⟩ := ih
    show _ < gap p (h + 1) (node (show₁ mk T k₀) (show₁ mk T k₁))
    rw [gap_node, ite_eq_right (show ¬ Const p (node (show₁ mk T k₀) (show₁ mk T k₁)) from fun h =>
      ho ((show₁_const hp (node k₀ k₁)).mp h))]
    have := Nat.two_pow_pos (h + 1)
    omega

end Trees

/-! ## Two fields are left -/

section Forms

variable {σ : Type} (A B : σ → Tree (Bool × σ)) (S : σ)

/-- What the client sees that asks for two fields after the result, of a piece of this form. `A` and `B` read them. -/
def view (y : Bool × Tree (Tree Bool)) : Tree (List Bool) :=
  if y.1 then (A S).bind fun x => show₁ (fun r z => [r, x.1, z.1]) (B x.2) y.2
  else (B S).bind fun x => show₁ (fun r z => [r, z.1, x.1]) (A x.2) y.2

/-- The form for the first field, and that for the second one. -/
def oneA (n : Tree (Bool × Tree (Tree Bool))) : Tree (Tree Bool) := n.bind fun y => if y.1 then leaf (y.2.bind id) else y.2
def oneB (n : Tree (Bool × Tree (Tree Bool))) : Tree (Tree Bool) := n.bind fun y => if y.1 then y.2 else leaf (y.2.bind id)

/-- The first field still shows both values after some reading of the second one. -/
def OpenA : Prop := Some (fun x => ¬ Const Prod.fst (A x.2)) (B S)
def OpenB : Prop := Some (fun x => ¬ Const Prod.fst (B x.2)) (A S)

instance : Decidable (OpenA A B S) := inferInstanceAs (Decidable (Some _ _))
instance : Decidable (OpenB A B S) := inferInstanceAs (Decidable (Some _ _))

/-- How long it takes until the value of the first field is fixed, if it is read at once, and if the second one is read first. -/
def direct (h : Nat) : Nat := gap Prod.fst h (A S)
def after (h : Nat) : Nat := gap atA h (view A B S (false, leaf (leaf false)))

variable {A B S}

theorem markA (v : Bool) : ∀ (r : Bool) (z : Bool × σ), atA [r, z.1, v] = z.1 := fun _ _ => rfl

theorem keepsA (k : Tree (Tree Bool)) :
    Keeps Prod.fst atA (A S) fun x : Bool × σ => show₁ (fun (r : Bool) (z : Bool × σ) => [r, x.1, z.1]) (B x.2) k :=
  all_of (fun x : Bool × σ => show₁_all (p := atA) (mk := fun (r : Bool) (z : Bool × σ) => [r, x.1, z.1]) (fun _ _ => rfl) k) _

theorem alike_late (k k' : Tree (Tree Bool)) : Alike (fun x : Bool × σ => show₁ (fun r z => [r, z.1, x.1]) (A x.2) k)
    (fun x => show₁ (fun r z => [r, z.1, x.1]) (A x.2) k') atA atA := fun x _ =>
  (show₁_val (q := Prod.fst) (p := atA) (markA x.1) k).trans (show₁_val (q := Prod.fst) (p := atA) (markA x.1) k').symm

theorem view_first (k : Tree (Tree Bool)) (h : Nat) : gap atA h (view A B S (true, k)) = direct A S h :=
  gap_keeps (keepsA k)

theorem view_leaf (k₀ : Tree Bool) : Ev fun h => gap atA h (view A B S (false, leaf k₀)) = after A B S h := by
  have le : ∀ c c' : Tree Bool, Ev fun h => gap atA h (view A B S (false, leaf c)) ≤ gap atA h (view A B S (false, leaf c')) :=
    fun c c' => gap_mono (alike_late _ _) (all_of (fun x => .of fun h => Nat.le_of_eq
      ((show₁_leaf (q := Prod.fst) (p := atA) (markA x.1) c h).trans (show₁_leaf (q := Prod.fst)
          (p := atA) (markA x.1) c' h).symm)) _)
  exact ((le k₀ _).and (le _ k₀)).imp fun h hh => Nat.le_antisymm hh.1 hh.2

theorem view_ge (k : Tree (Tree Bool)) : Ev fun h => after A B S h ≤ gap atA h (view A B S (false, k)) :=
  gap_mono (alike_late _ _) (all_of (fun x : Bool × σ => (show₁_ge (q := Prod.fst) (p := atA) (markA x.1) k).imp fun _ hh => by
    rw [show₁_leaf (q := Prod.fst) (p := atA) (markA x.1)]; exact hh) _)

theorem view_gt (ho : OpenA A B S) (k₀ k₁ : Tree (Tree Bool)) :
    Ev fun h => after A B S h < gap atA h (view A B S (false, node k₀ k₁)) :=
  gap_strict (alike_late _ _) (all_of (fun x : Bool × σ => (show₁_ge (q := Prod.fst)
      (p := atA) (markA x.1) (node k₀ k₁)).imp fun _ hh => by
      rw [show₁_leaf (q := Prod.fst) (p := atA) (markA x.1)]; exact hh) _)
    (ho.imp_ fun x hx => (show₁_gt (q := Prod.fst) (p := atA) (markA x.1) hx k₀ k₁).imp fun _ hh => by
      rw [show₁_leaf (q := Prod.fst) (p := atA) (markA x.1)]; exact hh)

/-- The value of the first field is open if it is so after some reading of the second one. -/
theorem view_open (ho : OpenA A B S) (k : Tree (Tree Bool)) : ¬ Const atA (view A B S (false, k)) := fun ⟨_, h⟩ =>
  (ho.both (all_bind.mp h)).elim fun x hx => hx.1 ⟨_, (show₁_val (q := Prod.fst) (p := atA) (markA x.1) k).mp hx.2⟩

/-- Two forms that ask for the second field first are seen. -/
theorem later_inj (ho : OpenA A B S) {k k' : Tree (Tree Bool)} (h : view A B S (false, k) = view A B S (false, k')) : k = k' :=
  (ho.both (Tree.bind_eq_iff.mp h)).elim fun _ hx =>
    show₁_inj (p := atA) (q := Prod.fst) hx.1 (fun _ _ => rfl) (fun _ _ _ e => (List.cons.inj e).1) hx.2

theorem first_inj (ho : OpenB A B S) {k k' : Tree (Tree Bool)} (h : view A B S (true, k) = view A B S (true, k')) : k = k' :=
  (ho.both (Tree.bind_eq_iff.mp h)).elim fun _ hx =>
    show₁_inj (p := atB) (q := Prod.fst) hx.1 (fun _ _ => rfl) (fun _ _ _ e => (List.cons.inj e).1) hx.2

/-! ### The first field is seen at once at least as soon -/

theorem all_late (hd : Ev fun h => direct A S h ≤ after A B S h) : ∀ n : Tree (Bool × Tree (Tree Bool)),
    Ev fun h => direct A S h ≤ gap atA h (n.bind (view A B S))
  | leaf (true, k) => .of fun h => Nat.le_of_eq (view_first k h).symm
  | leaf (false, k) => (hd.and (view_ge k)).imp fun _ h => Nat.le_trans h.1 h.2
  | node n₀ n₁ => ((gap_doubles Prod.fst (A S)).and ((all_late hd n₀).and (all_late hd n₁))).succ fun h ih => by
    obtain ⟨h₂, h₀, h₁⟩ := ih
    show gap _ _ _ ≤ gap atA (h + 1) (node (n₀.bind (view A B S)) (n₁.bind (view A B S)))
    unfold direct at h₀ h₁
    rw [gap_node]
    omega

theorem node_later (ha : ¬ Const Prod.fst (A S)) (hd : Ev fun h => direct A S h ≤ after A B S h)
    {n₀ n₁ : Tree (Bool × Tree (Tree Bool))} {k : Tree (Tree Bool)} :
    view A B S (true, k) ≠ (node n₀ n₁).bind (view A B S) := fun e =>
  ((gap_doubles Prod.fst (A S)).and ((all_late hd n₀).and (all_late hd n₁))).elim fun h ih => by
    obtain ⟨h₂, h₀, h₁⟩ := ih
    have ho : ¬ Const atA (view A B S (true, k)) := fun h => ha ((const_bind (keepsA k)).mp h)
    have e' : gap atA (h + 1) (view A B S (true, k)) = gap atA (h + 1) (node (n₀.bind (view A B S)) (n₁.bind (view A B S))) := by
      rw [e]; rfl
    rw [e] at ho
    rw [view_first, gap_node, ite_eq_right (show ¬ Const atA (node (n₀.bind (view A B S)) (n₁.bind (view A B S))) from ho)] at e'
    unfold direct at e' h₀ h₁
    have := Nat.two_pow_pos (h + 1)
    omega

/-- **The last order of the first field can go**, if its value is seen at once at least as soon as after the second one. -/
theorem first_goes (ha : ¬ Const Prod.fst (A S)) (ho : OpenA A B S) (hd : Ev fun h => direct A S h ≤ after A B S h) :
    ∀ {n n' : Tree (Bool × Tree (Tree Bool))}, n.bind (view A B S) = n'.bind (view A B S) → oneB n = oneB n' →
      oneA n = oneA n'
  | leaf (true, _), leaf (true, _), _, h => by cases (show _ = _ from h); rfl
  | leaf (false, _), leaf (false, _), h, _ => by rw [later_inj ho h]
  | leaf (true, k), leaf (false, k'), h, h' => mixed h h'
  | leaf (false, k), leaf (true, k'), h, h' => (mixed h.symm h'.symm).symm
  | leaf (true, _), node _ _, h, _ => (node_later ha hd h).elim
  | node _ _, leaf (true, _), h, _ => (node_later ha hd h.symm).elim
  | leaf (false, _), node _ _, _, h => nomatch h
  | node _ _, leaf (false, _), _, h => nomatch h
  | node _ _, node _ _, h, h' => by
    obtain ⟨h₀, h₁⟩ := Tree.node.inj h
    obtain ⟨h₀', h₁'⟩ := Tree.node.inj h'
    show node _ _ = node _ _
    exact congr (congrArg node (first_goes ha ho hd h₀ h₀')) (first_goes ha ho hd h₁ h₁')
where
  mixed {k k' : Tree (Tree Bool)} (h : view A B S (true, k) = view A B S (false, k')) (h' : k = leaf (k'.bind id)) :
      leaf (k.bind id) = k' := by
    cases k' with
    | leaf c => rw [h']; rfl
    | node k₀ k₁ =>
      refine (hd.and (view_gt ho k₀ k₁)).elim fun m hm => ?_
      have := view_first (A := A) (B := B) (S := S) k m
      rw [h] at this
      exact absurd (Nat.lt_of_le_of_lt hm.1 hm.2) (this ▸ Nat.lt_irrefl _)

/-! ### It is seen sooner after the second one -/

theorem all_open (ha : ¬ Const Prod.fst (A S)) (ho : OpenA A B S) : ∀ n : Tree (Bool × Tree (Tree Bool)),
    ¬ Const atA (n.bind (view A B S))
  | leaf (true, k) => fun h => ha ((const_bind (keepsA k)).mp h)
  | leaf (false, k) => view_open ho k
  | node n₀ _ => fun h => all_open ha ho n₀ h.left

/-- To put the second field first in each run doesn't make the mean larger. -/
theorem all_soon (ha : ¬ Const Prod.fst (A S)) (ho : OpenA A B S) (hd : Ev fun h => after A B S h < direct A S h) :
    ∀ n : Tree (Bool × Tree (Tree Bool)),
    (Ev fun h => gap atA h (view A B S (false, oneA n)) ≤ gap atA h (n.bind (view A B S))) ∧
      (Some (fun y => y.1 = true) n → Ev fun h => gap atA h (view A B S (false, oneA n)) < gap atA h (n.bind (view A B S)))
  | leaf (true, k) => by
    have : Ev fun h => gap atA h (view A B S (false, oneA (leaf (true, k)))) < gap atA h ((leaf (true, k)).bind (view A B S)) :=
      (hd.and (view_leaf (k.bind id))).imp fun h hh => by
        show gap atA h (view A B S (false, leaf (k.bind id))) < gap atA h (view A B S (true, k))
        rw [view_first, hh.2]
        exact hh.1
    exact ⟨this.imp fun _ => Nat.le_of_lt, fun _ => this⟩
  | leaf (false, k) => ⟨.of fun _ => Nat.le_refl _, fun h => nomatch h⟩
  | node n₀ n₁ => by
    obtain ⟨l₀, s₀⟩ := all_soon ha ho hd n₀
    obtain ⟨l₁, s₁⟩ := all_soon ha ho hd n₁
    have late : ∀ h, gap atA (h + 1) (view A B S (false, oneA (node n₀ n₁))) ≤
        2 ^ (h + 1) + (gap atA h (view A B S (false, oneA n₀)) + gap atA h (view A B S (false, oneA n₁))) :=
      gap_late (fun _ => rfl) (alike_late _ _) (B S)
    have e : ∀ h, gap atA (h + 1) ((node n₀ n₁).bind (view A B S)) =
        2 ^ (h + 1) + (gap atA h (n₀.bind (view A B S)) + gap atA h (n₁.bind (view A B S))) := fun h =>
      gap_node.trans (by rw [ite_eq_right (show ¬ Const atA (node (n₀.bind _) (n₁.bind _)) from all_open ha ho (node n₀ n₁))])
    refine ⟨(l₀.and l₁).succ fun h hh => ?_, fun hs => ?_⟩
    · have := late h; rw [e]; omega
    · rcases hs with hs | hs
      · exact ((s₀ hs).and l₁).succ fun h hh => by have := late h; rw [e]; omega
      · exact (l₀.and (s₁ hs)).succ fun h hh => by have := late h; rw [e]; omega

theorem keepsB {S' : σ} (k : Tree (Tree Bool)) :
    Keeps Prod.fst atB (B S') fun x : Bool × σ => show₁ (fun (r : Bool) (z : Bool × σ) => [r, z.1, x.1]) (A x.2) k :=
  all_of (fun x : Bool × σ => show₁_all (p := atB) (mk := fun (r : Bool) (z : Bool × σ) => [r, z.1, x.1]) (fun _ _ => rfl) k) _

/-- A form that asks for the second field at once isn't one that tosses first and asks for the second field first in each run. -/
theorem second_at_once {S' : σ} (hb : ¬ Const Prod.fst (B S')) {k : Tree (Tree Bool)} {n₀ n₁ : Tree (Bool × Tree (Tree Bool))}
    (h : view A B S' (false, k) = (node n₀ n₁).bind (view A B S')) : Some (fun y => y.1 = true) (node n₀ n₁) := by
  refine Decidable.byContradiction fun hn => ?_
  have start : ∀ {n : Tree (Bool × Tree (Tree Bool))}, (n.All fun y => ¬ y.1 = true) →
      n.All fun y => Starts Prod.fst atB (B S') (view A B S' y) := fun hn => hn.imp fun y hy => by
    obtain ⟨w, k'⟩ := y
    cases w with
    | true => exact (hy rfl).elim
    | false => exact begins k'
  have hn := not_some hn
  exact no_toss hb (begins k) (start hn.1) (start hn.2) h
where
  begins (k : Tree (Tree Bool)) : Starts Prod.fst atB (B S') (view A B S' (false, k)) :=
    ⟨_, keepsB k, rfl⟩

/-- **The last order of the second field can go**, if the value of the first one is seen sooner after the second one. The state
`S'` is one in which the second field is still open after the first one. -/
theorem second_goes {S' : σ} (ha : ¬ Const Prod.fst (A S)) (ho : OpenA A B S) (hd : Ev fun h => after A B S h < direct A S h)
    (hb : ¬ Const Prod.fst (B S')) (ho' : OpenB A B S') : ∀ {n n' : Tree (Bool × Tree (Tree Bool))},
    n.bind (view A B S) = n'.bind (view A B S) → n.bind (view A B S') = n'.bind (view A B S') → oneA n = oneA n' →
      oneB n = oneB n'
  | leaf (true, _), leaf (true, _), _, h, _ => by rw [first_inj ho' h]
  | leaf (false, _), leaf (false, _), _, _, h => by cases (show _ = _ from h); rfl
  | leaf (true, k), leaf (false, k'), h, _, h' => (mixed h h').elim
  | leaf (false, k), leaf (true, k'), h, _, h' => (mixed h.symm h'.symm).elim
  | leaf (true, _), node _ _, _, _, h => nomatch h
  | node _ _, leaf (true, _), _, _, h => nomatch h
  | leaf (false, _), node _ _, h, h₂, h' => (tossed h h₂ h').elim
  | node _ _, leaf (false, _), h, h₂, h' => (tossed h.symm h₂.symm h'.symm).elim
  | node _ _, node _ _, h, h₂, h' => by
    obtain ⟨h₀, h₁⟩ := Tree.node.inj h
    obtain ⟨h₀₂, h₁₂⟩ := Tree.node.inj h₂
    obtain ⟨h₀', h₁'⟩ := Tree.node.inj h'
    show node _ _ = node _ _
    exact congr (congrArg node (second_goes ha ho hd hb ho' h₀ h₀₂ h₀')) (second_goes ha ho hd hb ho' h₁ h₁₂ h₁')
where
  mixed {k k' : Tree (Tree Bool)} (h : view A B S (true, k) = view A B S (false, k')) (h' : leaf (k.bind id) = k') : False := by
    subst h'
    exact (hd.and (view_leaf (A := A) (B := B) (S := S) (k.bind id))).elim fun m hm => by
      have := view_first (A := A) (B := B) (S := S) k m
      rw [h, hm.2] at this
      exact absurd hm.1 (this ▸ Nat.lt_irrefl _)
  tossed {k : Tree (Tree Bool)} {n₀ n₁ : Tree (Bool × Tree (Tree Bool))}
      (h : view A B S (false, k) = (node n₀ n₁).bind (view A B S))
      (h₂ : view A B S' (false, k) = (node n₀ n₁).bind (view A B S')) (h' : k = oneA (node n₀ n₁)) : False :=
    ((all_soon ha ho hd (node n₀ n₁)).2 (second_at_once hb h₂)).elim fun m hm => by
      rw [← h, ← h'] at hm
      exact Nat.lt_irrefl _ hm

end Forms

/-! ## A field with one value -/

section Closed

variable {β : Type}

/-- What a piece does if all fields but one are known: it tosses, and gives the result without this field, or asks for it. -/
abbrev Way : Type := Tree (Bool ⊕ Tree Bool)

/-- What the client sees that asks for nothing after the result, for the field after it, and with all fields known. `v` is the
only value of the field, and `T` its reading. -/
def none_ (T : Tree β) : Bool ⊕ Tree Bool → Tree (List Bool)
  | .inl r => leaf [r]
  | .inr k => T.bind fun _ => k.bind fun r => leaf [r]
def last_ (v : Bool) (T : Tree β) : Bool ⊕ Tree Bool → Tree (List Bool)
  | .inl r => T.bind fun _ => leaf [r, v]
  | .inr k => T.bind fun _ => k.bind fun r => leaf [r, v]
def known_ : Bool ⊕ Tree Bool → Tree Bool
  | .inl r => leaf r
  | .inr k => k

/-- The mean number of coins in a run. -/
abbrev size : Nat → Tree β → Nat := cost fun _ => true

theorem size_node {t₀ t₁ : Tree β} {h : Nat} : size (h + 1) (node t₀ t₁) = 2 ^ (h + 1) + (size h t₀ + size h t₁) := rfl

theorem size_doubles (t : Tree β) : Ev fun h => size (h + 1) t = 2 * size h t := doubles _ t

theorem size_bind {γ : Type} {s : Tree γ} : ∀ t : Tree β, Ev fun h => size h (t.bind fun _ => s) = size h t + size h s
  | leaf y => .of fun h => by show size h s = _; rw [show size h (leaf y) = 0 from cost_leaf _ _ _, Nat.zero_add]
  | node t₀ t₁ => ((size_doubles s).and ((size_bind (s := s) t₀).and (size_bind (s := s) t₁))).succ fun h ih => by
    show size (h + 1) (node _ _) = _
    rw [size_node, size_node]
    have := ih.1
    unfold size at *
    omega

theorem size_results {γ : Type} {f : β → γ} : ∀ (t : Tree β) (h : Nat), size h (t.bind fun r => leaf (f r)) = size h t
  | _, 0 => rfl
  | leaf _, _ + 1 => rfl
  | node t₀ t₁, h + 1 => by
    show size (h + 1) (node _ _) = _
    rw [size_node, size_node, size_results t₀, size_results t₁]

variable {T : Tree β}

theorem size_most (hT : Ev fun h => 0 < size h T) : ∀ u : Way,
    (Ev fun h => size h (u.bind (none_ T)) ≤ size h (u.bind known_) + size h T) ∧
      (Some (fun y => y.isLeft = true) u → Ev fun h => size h (u.bind (none_ T)) < size h (u.bind known_) + size h T)
  | leaf (.inl r) => by
    have : Ev fun h => size h (leaf [r]) < size h (leaf r) + size h T := hT.imp fun h hh => by
      rw [show size h (leaf [r]) = 0 from cost_leaf _ _ _]; omega
    exact ⟨this.imp fun _ => Nat.le_of_lt, fun _ => this⟩
  | leaf (.inr k) => ⟨(size_bind (s := k.bind fun r => leaf [r]) T).imp fun h hh => by
      show size h (T.bind fun _ => k.bind fun r => leaf [r]) ≤ size h k + size h T
      rw [hh, size_results, Nat.add_comm]
      exact Nat.le_refl _, fun h => nomatch h⟩
  | node u₀ u₁ => by
    obtain ⟨l₀, s₀⟩ := size_most hT u₀
    obtain ⟨l₁, s₁⟩ := size_most hT u₁
    have e : ∀ h, size (h + 1) ((node u₀ u₁).bind (none_ T)) = 2 ^ (h + 1) + (size h (u₀.bind (none_ T)) +
        size h (u₁.bind (none_ T))) :=
      fun _ => rfl
    have e' : ∀ h, size (h + 1) ((node u₀ u₁).bind known_) = 2 ^ (h + 1) + (size h (u₀.bind known_) + size h (u₁.bind known_)) :=
      fun _ => rfl
    refine ⟨((size_doubles T).and (l₀.and l₁)).succ fun h hh => ?_, fun hs => ?_⟩
    · have := hh.1
      rw [e, e']
      unfold size at *
      omega
    · rcases hs with hs | hs
      · exact ((size_doubles T).and ((s₀ hs).and l₁)).succ fun h hh => by
          have := hh.1
          rw [e, e']
          unfold size at *
          omega
      · exact ((size_doubles T).and (l₀.and (s₁ hs))).succ fun h hh => by
          have := hh.1
          rw [e, e']
          unfold size at *
          omega

/-- **The last order of a field with one value says no more** than the two orders that ask for nothing after the result. -/
theorem closed_goes (v : Bool) : ∀ {u u' : Way}, u.bind (none_ T) = u'.bind (none_ T) → u.bind known_ = u'.bind known_ →
    u.bind (last_ v T) = u'.bind (last_ v T) := by
  cases T with
  | leaf y =>
    have e : ∀ u : Way, u.bind (last_ v (leaf y)) = (u.bind known_).bind fun r => leaf [r, v] := fun u => by
      rw [bind_bind]
      exact bind_congr (all_of (fun z => by cases z <;> rfl) u)
    exact fun {_ _} _ h => by rw [e, e, h]
  | node T₀ T₁ =>
    have hT : Ev fun h => 0 < size h (node T₀ T₁) := ⟨1, fun h hh => by
      cases h with
      | zero => exact absurd hh (by decide)
      | succ h => rw [size_node]; have := Nat.two_pow_pos (h + 1); omega⟩
    have asked : ∀ (k : Tree Bool) (u₀ u₁ : Way), (leaf (.inr k) : Way).bind (none_ (node T₀ T₁)) = (node u₀ u₁).bind
        (none_ (node T₀ T₁)) →
        (leaf (.inr k) : Way).bind known_ = (node u₀ u₁).bind known_ →
        (leaf (.inr k) : Way).bind (last_ v (node T₀ T₁)) = (node u₀ u₁).bind (last_ v (node T₀ T₁)) := by
      intro k u₀ u₁ hs h'
      have hn : ¬ Some (fun y => y.isLeft = true) (node u₀ u₁) := fun hl =>
        (((size_most hT (node u₀ u₁)).2 hl).and (size_bind (s := k.bind fun r => leaf [r]) (node T₀ T₁))).elim fun m hm => by
          have e : size m ((leaf (.inr k) : Way).bind (none_ (node T₀ T₁))) = size m (node T₀ T₁) + size m k :=
            hm.2.trans (by rw [size_results])
          have e' : size m ((leaf (.inr k) : Way).bind known_) = size m k := rfl
          have := hm.1
          rw [← hs, ← h', e, e'] at this
          omega
      have more : ∀ u : Way, (u.All fun y => ¬ y.isLeft = true) →
          u.bind (last_ v (node T₀ T₁)) = (u.bind (none_ (node T₀ T₁))).bind fun l => leaf (l ++ [v]) := fun u hu => by
        rw [bind_bind]
        refine bind_congr (hu.imp fun y hy => ?_)
        cases y with
        | inl _ => exact (hy rfl).elim
        | inr k =>
          show (node T₀ T₁).bind _ = ((node T₀ T₁).bind _).bind _
          rw [bind_bind]
          refine congrArg _ (funext fun _ => ?_)
          rw [bind_bind]
          rfl
      rw [more (leaf (.inr k)) (fun h => nomatch h), more _ (not_some hn), hs]
    intro u u' h h'
    induction u generalizing u' with
    | leaf y => cases u' with
      | leaf y' => cases y with
        | inl r => cases y' with
          | inl r' => cases (show leaf r = leaf r' from h'); rfl
          | inr k => exact nomatch h
        | inr k => cases y' with
          | inl r' => exact nomatch h
          | inr k' => cases (show k = k' from h'); rfl
      | node u₀ u₁ => cases y with
        | inl r => exact nomatch h'
        | inr k => exact asked _ _ _ h h'
    | node u₀ u₁ ih₀ ih₁ => cases u' with
      | leaf y => cases y with
        | inl r => exact nomatch h'
        | inr k => exact (asked _ _ _ h.symm h'.symm).symm
      | node w₀ w₁ =>
        obtain ⟨h₀, h₁⟩ := Tree.node.inj h
        obtain ⟨h₀', h₁'⟩ := Tree.node.inj h'
        show node _ _ = node _ _
        exact congr (congrArg node (ih₀ h₀ h₀')) (ih₁ h₁ h₁')

end Closed

end Cleap.Trace.Obs.Coins.LastOne
