import Cleap.Bridge.REP53Quick
import Cleap.Bridge.REP54Need

/-!
# Cleap.Bridge.REP68Any: families of any orders at all (step REP68)

doc/TASK-LEAN-AFTER-811.md; doc/DESIGN.md D24, D33, Q22. An order asks for some fields, the result, and more fields.
Step REP54 has the least number of orders that decide every client, for orders that name the first fields in the order
of the environment and no field twice. Here an order may be any two lists of fields.

* `again_put`, `again_take`: to ask for a bit again tells no more.
* `tidy`, **`tidy_iff`**: each order says the same as one of the kind that step REP54 considers. The first fields go in
  the order of the environment, and after the result only fields count that weren't asked for before.
* **`decides_any`**: so a family of any orders decides exactly if the tidy ones meet the condition of step REP46, and
  **`least_any`**: the bound holds for it, also if the orders that say the same are counted once. `least_nodup`: a
  family of the least size has no two orders that say the same.
* `least_by`: the bound from any lower bounds for the tables, one for each number of fields that are left.
-/

namespace Cleap.Trace.Obs.FieldsEnv

open KicsLean

/-! ## Asking again -/

section Again

variable {a : Ty} {x : L a} {l : Leaf a}

/-- The value of a bit in the middle of a run that ended, and that the bit is known from then on. -/
theorem value_at {p q : List (Leaf a)} {D D' : DecisionMap} {ks r vs : List Bool}
    (h : demands (p ++ l :: q) x D ks = .ok vs D' r) :
    ∃ us v ws, vs = us ++ v :: ws ∧ us.length = p.length ∧ Settled x l v D' := by
  rw [demands_append] at h
  cases h₁ : demands p x D ks with
  | need i => rw [h₁] at h; cases h
  | bad => rw [h₁] at h; cases h
  | ok us D₁ r₁ =>
    rw [h₁] at h
    change ((((demand l x D₁ r₁).bind _).bind _)) = _ at h
    cases h₂ : demand l x D₁ r₁ with
    | need i => rw [h₂] at h; cases h
    | bad => rw [h₂] at h; cases h
    | ok v D₂ r₂ =>
      rw [h₂] at h
      change (((demands q x D₂ r₂).bind _).bind _) = _ at h
      cases h₃ : demands q x D₂ r₂ with
      | need i => rw [h₃] at h; cases h
      | bad => rw [h₃] at h; cases h
      | ok ws D₃ r₃ =>
        rw [h₃] at h
        cases h
        exact ⟨us, v, ws, rfl, demands_length h₁, Settled.mono (demand_ends _ x h₂).settled (demands_ends q x h₃).ext⟩

/-- The value at the place `i` once more, at the place `n`. -/
def putAgain (i n : Nat) (vs : List Bool) : List Bool := vs.take n ++ (vs.drop i).take 1 ++ vs.drop n
/-- The value at the place `n` left out. -/
def leaveOut (n : Nat) (vs : List Bool) : List Bool := vs.take n ++ vs.drop (n + 1)

/-- **To ask for a bit again** changes nothing in the run but the list of values. -/
theorem again_run (p q t : List (Leaf a)) (D : DecisionMap) (ks : List Bool) :
    demands ((p ++ l :: q) ++ l :: t) x D ks = (demands ((p ++ l :: q) ++ t) x D ks).bind (fun vs D r =>
        .ok (putAgain p.length (p ++ l :: q).length vs) D r) ∧
      demands ((p ++ l :: q) ++ t) x D ks = (demands ((p ++ l :: q) ++ l :: t) x D ks).bind fun vs D r =>
        .ok (leaveOut (p ++ l :: q).length vs) D r := by
  rw [demands_append (p ++ l :: q) t, demands_append (p ++ l :: q) (l :: t)]
  cases h : demands (p ++ l :: q) x D ks with
  | need i => exact ⟨rfl, rfl⟩
  | bad => exact ⟨rfl, rfl⟩
  | ok vs D' r =>
    obtain ⟨us, v, ws, rfl, hl, hs⟩ := value_at h
    have len := demands_length h
    change ((((demand l x D' r).bind _).bind _)) = (((demands t x D' r).bind _).bind _) ∧
      ((demands t x D' r).bind _) = ((((demand l x D' r).bind _).bind _).bind _)
    rw [hs D' (Ext.refl _) r]
    change (((demands t x D' r).bind _).bind _) = (((demands t x D' r).bind _).bind _) ∧
      ((demands t x D' r).bind _) = ((((demands t x D' r).bind _).bind _).bind _)
    cases demands t x D' r with
    | need i => exact ⟨rfl, rfl⟩
    | bad => exact ⟨rfl, rfl⟩
    | ok zs D'' r' =>
      refine ⟨congrArg (Walk.ok · D'' r') ?_, congrArg (Walk.ok · D'' r') ?_⟩
      · unfold putAgain
        rw [← len, List.take_left, List.drop_left, ← hl, List.append_assoc us (v :: ws) zs, List.drop_left,
          List.append_assoc (us ++ v :: ws)]
        rfl
      · unfold leaveOut
        rw [← len, List.take_left, ← List.drop_drop, List.drop_left]
        rfl

variable {x' : L a} {P P' : ID → Option Nat}

theorem again_put {s t : List (Leaf a)} (hl : l ∈ s)
    (h : ∀ ks, LikeLog P P' (demands (s ++ t) x [] ks) (demands (s ++ t) x' [] ks)) (ks : List Bool) :
    LikeLog P P' (demands (s ++ l :: t) x [] ks) (demands (s ++ l :: t) x' [] ks) := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hl
  rw [(again_run p q t [] ks).1, (again_run p q t [] ks).1]
  exact (h ks).bind fun _ _ _ _ _ ⟨hv, hD⟩ => ⟨rfl, by rw [hv], hD⟩

theorem again_take {s t : List (Leaf a)} (hl : l ∈ s)
    (h : ∀ ks, LikeLog P P' (demands (s ++ l :: t) x [] ks) (demands (s ++ l :: t) x' [] ks)) (ks : List Bool) :
    LikeLog P P' (demands (s ++ t) x [] ks) (demands (s ++ t) x' [] ks) := by
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hl
  rw [(again_run p q t [] ks).2, (again_run p q t [] ks).2]
  exact (h ks).bind fun _ _ _ _ _ ⟨hv, hD⟩ => ⟨rfl, by rw [hv], hD⟩

end Again

/-! ## Tidy orders -/

section Tidy

/-- The members of a list that weren't seen before, each once. -/
def fresh {α : Type} [DecidableEq α] : List α → List α → List α
  | _, [] => []
  | seen, x :: t => if x ∈ seen then fresh seen t else x :: fresh (x :: seen) t

theorem mem_fresh {α : Type} [DecidableEq α] {x : α} : ∀ {t seen : List α}, x ∈ fresh seen t ↔ x ∈ t ∧ x ∉ seen
  | [], _ => ⟨nofun, fun h => nomatch h.1⟩
  | y :: t, seen => by
    unfold fresh
    by_cases h : y ∈ seen
    · rw [ite_eq_left h, mem_fresh, List.mem_cons]
      exact ⟨fun ⟨a, b⟩ => ⟨.inr a, b⟩, fun ⟨a, b⟩ => ⟨a.resolve_left fun e => b (e ▸ h), b⟩⟩
    · rw [ite_eq_right h, List.mem_cons, mem_fresh, List.mem_cons, List.mem_cons]
      constructor
      · rintro (rfl | ⟨a, b⟩)
        · exact ⟨.inl rfl, h⟩
        · exact ⟨.inr a, fun c => b (.inr c)⟩
      · rintro ⟨a, b⟩
        by_cases e : x = y
        · exact .inl e
        · exact .inr ⟨a.resolve_left e, fun c => c.elim e b⟩

theorem fresh_nodup {α : Type} [DecidableEq α] : ∀ (t seen : List α), (fresh seen t).Nodup
  | [], _ => .nil
  | y :: t, seen => by
    unfold fresh
    by_cases h : y ∈ seen
    · rw [ite_eq_left h]; exact fresh_nodup t seen
    · rw [ite_eq_right h]
      exact List.nodup_cons.mpr ⟨fun h => (mem_fresh.mp h).2 List.mem_cons_self, fresh_nodup t _⟩

/-- A list without repetitions, of members not seen before, stays as it is. -/
theorem fresh_self {α : Type} [DecidableEq α] : ∀ {t seen : List α}, t.Nodup → (∀ x ∈ t, x ∉ seen) → fresh seen t = t
  | [], _, _, _ => rfl
  | y :: t, seen, hn, h => by
    obtain ⟨hy, hn⟩ := List.nodup_cons.mp hn
    unfold fresh
    rw [ite_eq_right (h y List.mem_cons_self), fresh_self hn fun x hx hs => ?_]
    rcases List.mem_cons.mp hs with rfl | hs
    · exact hy hx
    · exact h x (List.mem_cons_of_mem _ hx) hs

variable {c : Ty} {d : Tm [] c} {e e' : Tm [.shared c] .bit}

/-- After the result, a field that was asked for before tells nothing. -/
theorem fresh_iff {g : List (Leaf c)} : ∀ (t s seen : List (Leaf c)), (∀ l, l ∈ seen ↔ l ∈ g ∨ l ∈ s) →
    (SameOn d e e' (order g (s ++ fresh seen t)) ↔ SameOn d e e' (order g (s ++ t)))
  | [], _, _, _ => Iff.rfl
  | l :: t, s, seen, h => by
    have cut : ∀ t, order g (s ++ t) = order g s ++ t.map field := fun t => by
      rw [order, List.map_append, List.append_assoc]; rfl
    unfold fresh
    by_cases hl : l ∈ seen
    · rw [ite_eq_left hl, fresh_iff t s seen h, cut, cut]
      have hm : field l ∈ order g s := ((h l).mp hl).elim
        (fun h => List.mem_append_left _ (List.mem_map_of_mem h))
        (fun h => List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map_of_mem h)))
      exact ⟨fun h => again_put hm h, fun h => again_take hm h⟩
    · rw [ite_eq_right hl]
      have := fresh_iff (g := g) t (s ++ [l]) (l :: seen) fun m => by
        rw [List.mem_cons, List.mem_append, List.mem_singleton, h m]
        exact ⟨fun h => h.elim (fun h => .inr (.inr h)) (·.imp id .inl),
          fun h => h.elim (fun h => .inr (.inl h)) (·.elim (fun h => .inr (.inr h)) .inl)⟩
      rwa [List.append_assoc, List.append_assoc] at this

end Tidy

end Cleap.Trace.Obs.FieldsEnv

namespace Cleap.Trace.Obs.Coins.Any.Chain

open FieldsEnv

variable {c : Ty}

/-- **The tidy order**: the first fields in the order of the environment, and after the result the new ones, each
once. -/
def tidy (o : Order c) : Order c := ((Leaf.all c).filter fun l => decide (l ∈ o.1), fresh o.1 o.2)

theorem tidy_mem {o : Order c} (l : Leaf c) : l ∈ (tidy o).1 ↔ l ∈ o.1 := by
  unfold tidy
  rw [List.mem_filter, decide_eq_true_iff]
  exact and_iff_right l.mem_all

theorem tidy_order (o : Order c) : IsOrder (tidy o) :=
  ⟨filter_parts _ _, fresh_nodup _ _, fun l hl h => (mem_fresh.mp hl).2 ((tidy_mem l).mp h)⟩

/-- The orders of step REP54 are tidy already. -/
theorem tidy_self {o : Order c} (h : IsOrder o) : tidy o = o :=
  Prod.ext (parts_eq (nodup_all c) h.before) (fresh_self h.nodup h.apart)

/-- **The tidy order says the same.** -/
theorem tidy_iff {d : Tm [] c} {e e' : Tm [.shared c] .bit} (o : Order c) :
    SameOn d e e' (order (tidy o).1 (tidy o).2) ↔ SameOn d e e' (order o.1 o.2) :=
  Iff.trans ⟨before (fun l => (tidy_mem l).mp) fun l => (tidy_mem l).mpr,
    before (fun l => (tidy_mem l).mpr) fun l => (tidy_mem l).mp⟩
    (fresh_iff o.2 [] o.1 fun _ => (or_iff_left List.not_mem_nil).symm)

/-- Whether a family decides depends on its members only. -/
theorem decides_mono {F G : List (Order c)} (h : ∀ o ∈ F, o ∈ G) (hd : Decides F) : Decides G :=
  fun d e e' hs => hd d e e' fun o ho => hs o (h o ho)

theorem decides_tidy {F : List (Order c)} : Decides F ↔ Decides (F.map tidy) := by
  constructor
  · exact fun h d e e' hs => h d e e' fun o ho => (tidy_iff o).mp (hs _ (List.mem_map_of_mem ho))
  · refine fun h d e e' hs => h d e e' fun _ ho => ?_
    obtain ⟨o, h₁, rfl⟩ := List.mem_map.mp ho
    exact (tidy_iff o).mpr (hs o h₁)

theorem tidy_orders (F : List (Order c)) : ∀ o ∈ F.map tidy, IsOrder o := fun o ho => by
  obtain ⟨o, _, rfl⟩ := List.mem_map.mp ho
  exact tidy_order o

/-- **Which families decide, of any orders**: those whose tidy orders meet the condition of step REP46. -/
theorem decides_any {F : List (Order c)} : Decides F ↔ Meets (F.map tidy) :=
  decides_tidy.trans (decides_iff (tidy_orders F))

/-- **The bound for any orders.** -/
theorem least_any {F : List (Order c)} (hd : Decides F) : total low (Leaf.all c).length ≤ F.length :=
  Nat.le_trans (least (tidy_orders F) (decides_tidy.mp hd)) (Nat.le_of_eq (List.length_map _))

/-- **Orders that say the same count once**, whatever list `G` has them all. -/
theorem least_same {F G : List (Order c)} (h : ∀ o ∈ F, tidy o ∈ G.map tidy) (hd : Decides F) :
    total low (Leaf.all c).length ≤ G.length :=
  least_any (decides_tidy.mpr (decides_mono (fun _ ho => by
    obtain ⟨o, h₁, rfl⟩ := List.mem_map.mp ho
    exact h o h₁) (decides_tidy.mp hd)))

/-- **A family of the least size has no two orders that say the same**, and none twice. -/
theorem least_nodup {F : List (Order c)} (hd : Decides F) (hl : F.length ≤ total low (Leaf.all c).length) :
    (F.map tidy).Nodup := by
  have key : ∀ p q, F = p ++ q → (q.map tidy).Nodup := fun p q => by
    induction q generalizing p with
    | nil => exact fun _ => .nil
    | cons o q ih =>
      intro e
      refine List.nodup_cons.mpr ⟨fun ho => ?_, ih (p ++ [o]) (by rw [e, List.append_assoc]; rfl)⟩
      have := least_same (G := p ++ q) (fun o' h => ?_) hd
      · rw [e, List.length_append, List.length_cons] at hl
        rw [List.length_append] at this
        omega
      · rw [List.map_append]
        rcases List.mem_append.mp (e ▸ h) with h | h
        · exact List.mem_append_left _ (List.mem_map_of_mem h)
        · rcases List.mem_cons.mp h with rfl | h
          · exact List.mem_append_right _ ho
          · exact List.mem_append_right _ (List.mem_map_of_mem h)
  exact key [] F rfl

/-- **The bound from bounds for the tables**: if a table for `k` fields that are left needs `t k` tails, for each `k`, a
family that decides needs their sum over the first fields. Step REP46 has `low` for `t`. -/
theorem least_by {t : Nat → Nat} (ht : ∀ (ws : List (List (Leaf c))) (xs : List (Leaf c)), xs.Nodup →
    Passes ws (wanted xs) xs → t xs.length ≤ ws.length) {F : List (Order c)} (hd : Decides F) :
    total t (Leaf.all c).length ≤ F.length := by
  have hF := decides_any.mp hd
  rw [← List.length_map tidy (as := F)]
  refine Nat.le_trans ?_ (sum_tails (parts_nodup (nodup_all c)) (F.map tidy))
  rw [← sum_parts]
  have : ∀ gs : List (List (Leaf c)), (∀ g ∈ gs, g ∈ parts (Leaf.all c)) →
      (gs.map fun g => t (rest g).length).sum ≤ (gs.map fun g => (tailsAt (F.map tidy) g).length).sum := by
    intro gs
    induction gs with
    | nil => exact fun _ => Nat.le_refl _
    | cons g gs ih =>
      intro h
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons]
      exact Nat.add_le_add (ht _ _ (rest_nodup g) (hF g (h g List.mem_cons_self)))
        (ih fun g hg => h g (List.mem_cons_of_mem _ hg))
  exact this _ fun _ h => h

end Cleap.Trace.Obs.Coins.Any.Chain
