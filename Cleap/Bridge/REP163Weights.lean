import Cleap.Bridge.REP128Open

/-!
# Cleap.Bridge.REP163Weights: how far a list of tails can be changed without getting shorter (step REP163)

doc/TASK-LEAN-AFTER-1379.md; doc/DESIGN.md D24, D33, Q22. A *demand* is a field `m` and a tail `u` without it. A tail serves it if it is
`u` once `m` is taken out. `Serves xs ws`: the list `ws` serves all demands.

Each demand gets a weight. The *load* of a tail is the sum of the weights of its demands. Let the loads of a list `L` add up to no more
than all weights, and let each tail outside of `L` have a load of at most `D`.

* **`lacks`**: each shorter list that serves all demands leaves out tails of `L` that lack `D` together.
* **`region`**: if some tails of `L` stay, and the others lack less than `D` together, then no such list is shorter.
* **`many`**: if no tail of `L` lacks more than `e`, a shorter list leaves out more than `k` tails, for `e * k < D`.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Weights

open Bij (perm_front)

variable {α : Type} [DecidableEq α]

/-! ## Sums -/

/-- The sum of the values of a list. -/
noncomputable def sum {β : Type} (f : β → Nat) (l : List β) : Nat := List.rec 0 (fun x _ n => Nat.add (f x) n) l

theorem sum_cons {β : Type} {f : β → Nat} {x : β} {l : List β} : sum f (x :: l) = f x + sum f l := rfl

theorem sum_perm {β : Type} {f : β → Nat} {l l' : List β} (p : l.Perm l') : sum f l = sum f l' := by
  induction p with
  | nil => rfl
  | cons x _ ih => rw [sum_cons, sum_cons, ih]
  | swap x y l => rw [sum_cons, sum_cons, sum_cons, sum_cons, Nat.add_left_comm]
  | trans _ _ h h' => exact h.trans h'

theorem sum_map {β γ : Type} {f : γ → Nat} {g : β → γ} : ∀ {l : List β}, sum f (l.map g) = sum (fun x => f (g x)) l
  | [] => rfl
  | x :: l => by rw [List.map_cons, sum_cons, sum_cons, sum_map]

/-- A sum over fewer elements isn't larger. -/
theorem sum_sub {β : Type} [DecidableEq β] {f : β → Nat} : ∀ {l l' : List β}, l.Nodup → (∀ x ∈ l, x ∈ l') → sum f l ≤ sum f l'
  | [], _, _, _ => Nat.zero_le _
  | x :: l, l', hn, h => by
    obtain ⟨hx, hn⟩ := List.nodup_cons.mp hn
    have p := perm_front (h x List.mem_cons_self)
    rw [sum_perm p]
    refine Nat.add_le_add_left (sum_sub hn fun y hy => ?_) _
    exact (List.mem_cons.mp (p.mem_iff.mp (h y (List.mem_cons_of_mem _ hy)))).resolve_left fun e => hx (e ▸ hy)

theorem sum_le {β : Type} {f g : β → Nat} : ∀ {l : List β}, (∀ x ∈ l, f x ≤ g x) → sum f l ≤ sum g l
  | [], _ => Nat.le_refl _
  | x :: _, h => Nat.add_le_add (h x List.mem_cons_self) (sum_le fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem sum_same {β : Type} {n : Nat} : ∀ {l : List β}, sum (fun _ => n) l = n * l.length
  | [] => rfl
  | x :: l => by rw [sum_cons, sum_same, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem sum_add {β : Type} {f g : β → Nat} : ∀ {l : List β}, sum (fun x => f x + g x) l = sum f l + sum g l
  | [] => rfl
  | x :: l => by rw [sum_cons, sum_cons, sum_cons, sum_add, Nat.add_add_add_comm]

theorem sum_swap {β γ : Type} {f : β → γ → Nat} {k : List γ} : ∀ {l : List β},
    sum (fun x => sum (f x) k) l = sum (fun y => sum (fun x => f x y) l) k
  | [] => by
    show 0 = sum (fun _ => 0) k
    rw [sum_same, Nat.zero_mul]
  | x :: l => by rw [sum_cons, sum_swap, ← sum_add]; rfl

/-- A list in two parts. -/
theorem sum_split {β : Type} {f : β → Nat} {p : β → Bool} : ∀ {l : List β},
    sum f l = sum f (l.filter p) + sum f (l.filter fun x => !p x)
  | [] => rfl
  | x :: l => by
    rw [List.filter_cons, List.filter_cons, sum_cons, sum_split (p := p) (l := l)]
    cases p x with
    | true => exact (Nat.add_assoc ..).symm
    | false => exact Nat.add_left_comm ..

/-! ## Lists that serve all demands -/

/-- **The list serves all demands** over the fields `xs`. -/
def Serves (xs : List α) (ws : List (List α)) : Prop :=
  ∀ m ∈ xs, ∀ u ∈ Extra.targets xs m, ∃ w ∈ ws, without m w = u

variable (y : α → List α → Nat) (xs : List α)

/-- The load of a tail. -/
noncomputable def load (w : List α) : Nat := sum (fun m => y m (without m w)) xs

/-- All weights. -/
noncomputable def total : Nat := sum (fun m => sum (y m) (Extra.targets xs m)) xs

variable {y xs} {ws L : List (List α)} {D : Nat}

/-- **A list that serves all demands carries all weights.** -/
theorem carries (S : Serves xs ws) (hx : xs.Nodup) : total y xs ≤ sum (load y xs) ws := by
  refine Nat.le_trans (sum_le fun m hm => ?_) (Nat.le_of_eq sum_swap.symm)
  rw [← sum_map (f := y m) (g := without m)]
  refine sum_sub (Extra.targets_nodup hx m) fun u hu => ?_
  obtain ⟨w, hw, e⟩ := S m hm u hu
  exact e ▸ List.mem_map_of_mem hw

/-- The tails of `L` that `ws` leaves out. -/
def gone (L ws : List (List α)) : List (List α) := L.filter fun w => !decide (w ∈ ws)

theorem mem_gone {w : List α} : w ∈ gone L ws ↔ w ∈ L ∧ w ∉ ws := by
  unfold gone
  rw [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]

/-- **A shorter list leaves out tails that lack `D` together.** -/
theorem lacks (S : Serves xs ws) (hx : xs.Nodup) (hw : ws.Nodup) (hL : L.Nodup) (all : sum (load y xs) L ≤ total y xs)
    (cap : ∀ w ∈ ws, w ∉ L → load y xs w ≤ D) (short : ws.length < L.length) :
    D ≤ sum (fun w => D - load y xs w) (gone L ws) := by
  have h := Nat.le_trans all (carries (y := y) S hx)
  have both {f : List α → Nat} : sum f (L.filter fun w => decide (w ∈ ws)) = sum f (ws.filter fun w => decide (w ∈ L)) := by
    have sub {l l' : List (List α)} (hn : l.Nodup) : sum f (l.filter fun w => decide (w ∈ l')) ≤ sum f (l'.filter fun w => decide (w ∈ l)) :=
      sum_sub (hn.sublist List.filter_sublist) fun w hw => by
        obtain ⟨h, h'⟩ := List.mem_filter.mp hw
        exact List.mem_filter.mpr ⟨of_decide_eq_true h', decide_eq_true h⟩
    exact Nat.le_antisymm (sub hL) (sub hw)
  have new : sum (load y xs) (gone ws L) ≤ D * (gone ws L).length := sum_same (n := D) ▸ sum_le fun w hw =>
    cap w (mem_gone.mp hw).1 (mem_gone.mp hw).2
  have old : D * (gone L ws).length ≤ sum (fun w => D - load y xs w) (gone L ws) + sum (load y xs) (gone L ws) := by
    rw [← sum_add, ← sum_same (n := D)]
    exact sum_le fun w _ => Nat.sub_le_iff_le_add.mp (Nat.le_refl _)
  have count {l : List (List α)} : l.length = sum (fun _ => 1) l := by rw [sum_same, Nat.one_mul]
  rw [sum_split (p := fun w => decide (w ∈ ws)), sum_split (l := ws) (p := fun w => decide (w ∈ L)), both] at h
  rw [count, count, sum_split (p := fun w => decide (w ∈ ws)) (l := L), sum_split (l := ws) (p := fun w => decide (w ∈ L)), both] at short
  have h : sum (load y xs) (gone L ws) ≤ sum (load y xs) (gone ws L) := Nat.le_of_add_le_add_left h
  have less : sum (fun _ => 1) (gone ws L) < sum (fun _ => 1) (gone L ws) := Nat.lt_of_add_lt_add_left short
  rw [← count, ← count] at less
  have more : D * (gone ws L).length + D ≤ D * (gone L ws).length := Nat.mul_succ .. ▸ Nat.mul_le_mul_left D less
  omega

/-- **If the tails `stay` aren't touched, no list is shorter.** -/
theorem region {stay : List α → Bool} (S : Serves xs ws) (hx : xs.Nodup) (hw : ws.Nodup) (hL : L.Nodup)
    (all : sum (load y xs) L ≤ total y xs) (cap : ∀ w ∈ ws, w ∉ L → load y xs w ≤ D)
    (few : sum (fun w => D - load y xs w) (L.filter fun w => !stay w) < D) (kept : ∀ w ∈ L, stay w = true → w ∈ ws) :
    L.length ≤ ws.length := Nat.le_of_not_lt fun short => by
  refine Nat.not_le_of_lt few (Nat.le_trans (lacks S hx hw hL all cap short) ?_)
  refine sum_sub (hL.sublist List.filter_sublist) fun w hw => ?_
  obtain ⟨h, no⟩ := mem_gone.mp hw
  refine List.mem_filter.mpr ⟨h, ?_⟩
  cases e : stay w with
  | false => rfl
  | true => exact (no (kept w h e)).elim

/-- What the tails outside of `stay` lack together, found from the tails in `kept` alone: the loads of `L` are at least all weights. -/
theorem few_of {stay : List α → Bool} {kept : List (List α)} (S : Serves xs L) (hx : xs.Nodup) (cap : ∀ w ∈ L, load y xs w ≤ D)
    (hk : kept.Nodup) (hs : ∀ w ∈ kept, w ∈ L ∧ stay w = true)
    (h : D * L.length < total y xs + (D + sum (fun w => D - load y xs w) kept)) :
    sum (fun w => D - load y xs w) (L.filter fun w => !stay w) < D := by
  have all := carries (y := y) S hx
  have both : sum (fun w => D - load y xs w) L + sum (load y xs) L ≤ D * L.length := by
    rw [← sum_add, ← sum_same (n := D)]
    exact sum_le fun w hw => Nat.le_of_eq (Nat.sub_add_cancel (cap w hw))
  have part : sum (fun w => D - load y xs w) kept ≤ sum (fun w => D - load y xs w) (L.filter stay) :=
    sum_sub hk fun w hw => List.mem_filter.mpr (hs w hw)
  rw [sum_split (p := stay)] at both
  omega

/-- **A shorter list leaves out many tails.** -/
theorem many {e k : Nat} (S : Serves xs ws) (hx : xs.Nodup) (hw : ws.Nodup) (hL : L.Nodup)
    (all : sum (load y xs) L ≤ total y xs) (cap : ∀ w ∈ ws, w ∉ L → load y xs w ≤ D) (each : ∀ w ∈ L, D - load y xs w ≤ e)
    (big : e * k < D) (short : ws.length < L.length) : k < (gone L ws).length := Nat.lt_of_not_le fun h => by
  have := Nat.le_trans (lacks S hx hw hL all cap short) (sum_le (g := fun _ => e) fun w hw => each w (mem_gone.mp hw).1)
  rw [sum_same] at this
  exact Nat.not_le_of_lt big (Nat.le_trans this (Nat.mul_le_mul_left e h))

end Cleap.Trace.Obs.FieldsEnv.Weights
