import Cleap.Bridge.REP95Reduce
import Cleap.Bridge.REP121Order

/-!
# Cleap.Bridge.REP121Near: neighbours in the order of the pairs, and more fields (step REP121)

doc/TASK-LEAN-AFTER-1147.md; doc/DESIGN.md D24, D33, Q22.

* **`Near`**: a list has its fields backwards, and no other field is between them. This is said by the pairs of the table,
  so it needs no names. `near_of`: it follows from the places.
* `Near.of_keep`: for more fields it is enough to look at six of them at a time.
* **`one_face`**: a table with two extra lists `p` and `q`. Without a field that only `p` has, `q` is the only one.
-/

namespace Cleap.Trace.Obs.FieldsEnv

open Absent (Word pos)

variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs ys p q : List α}

/-- With one extra list that is absent, no tail is there twice. -/
theorem Rest.Surplus.distinct (S : Rest.Surplus ws xs [q]) (hx : xs.Nodup) (h₄ : 4 ≤ xs.length) (ho : [] ∈ ws)
    (absent : q ∉ ws) : ws.Nodup := by
  obtain ⟨O, e⟩ := S.oneMore hx h₄ ho
  exact (O.surplus hx h₄ ho (e ▸ absent)).distinct

namespace Single

/-- **The fields of `q` are neighbours, and `q` has them backwards.** Another field comes after all of them or before all of
them. `free` are the fields that this is said of. -/
structure Near (ws : List (List α)) (free q : List α) : Prop where
  back : q.Pairwise fun x y => [y, x] ∈ ws
  out : ∀ z ∈ free, z ∉ q → (∀ x ∈ q, [x, z] ∈ ws) ∨ ∀ x ∈ q, [z, x] ∈ ws

theorem pos_lt {x : α} : ∀ {ys : List α}, x ∈ ys → pos x ys < ys.length
  | a :: ys, h => by
    unfold pos
    by_cases e : x = a
    · rw [ite_eq_left e]; exact Nat.succ_pos _
    · rw [ite_eq_right e]; exact Nat.succ_lt_succ (pos_lt ((List.mem_cons.mp h).resolve_left e))

/-- Along a listing in which all pairs run, a smaller place comes first. -/
theorem runs_pos : ∀ {ys : List α}, Runs ws ys → ∀ {x y : α}, x ∈ ys → y ∈ ys → pos x ys < pos y ys → [x, y] ∈ ws
  | a :: ys, R, x, y, hx, hy, h => by
    obtain ⟨h₁, R⟩ := List.pairwise_cons.mp R
    unfold pos at h
    by_cases ey : y = a
    · rw [ite_eq_left ey] at h; exact (Nat.not_lt_zero _ h).elim
    · rw [ite_eq_right ey] at h
      have hy := (List.mem_cons.mp hy).resolve_left ey
      by_cases ex : x = a
      · exact ex ▸ h₁ y hy
      · rw [ite_eq_right ex] at h
        exact runs_pos R ((List.mem_cons.mp hx).resolve_left ex) hy (Nat.lt_of_succ_lt_succ h)

/-- The same by places: each is greater than the next, and the others are greater than all or less than all. -/
def near (w : Word) : Bool :=
  decide (w.Pairwise fun a b => b < a) &&
    (List.range 6).all fun k => w.elem k || w.all (Nat.blt · k) || w.all (Nat.blt k ·)

theorem near_of (R : Runs ws ys) (h₆ : ys.length = 6) (oq : ∀ x ∈ q, x ∈ ys) (h : near (q.map fun x => pos x ys) = true) :
    Near ws ys q := by
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨(List.pairwise_map.mp (of_decide_eq_true h₁)).imp_of_mem fun hx hy h => runs_pos R (oq _ hy) (oq _ hx) h,
    fun z hz no => ?_⟩
  have := List.all_eq_true.mp h₂ (pos z ys) (List.mem_range.mpr (h₆ ▸ pos_lt hz))
  rcases Bool.or_eq_true_iff.mp this with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain ⟨x, hx, e⟩ := List.mem_map.mp (List.elem_iff.mp h)
      exact (no (Absent.pos_inj (oq x hx) hz e ▸ hx)).elim
    · exact .inl fun x hx => runs_pos R (oq x hx) hz (Nat.blt_eq.mp (List.all_eq_true.mp h _ (List.mem_map_of_mem hx)))
  · exact .inr fun x hx => runs_pos R hz (oq x hx) (Nat.blt_eq.mp (List.all_eq_true.mp h _ (List.mem_map_of_mem hx)))

theorem Near.of_keep {free : List α} (h : Near (keep ys ws) free q) : Near ws free q :=
  ⟨h.back.imp fun h => (mem_keep.mp h).1, fun z hz no => (h.out z hz no).imp (fun h x hx => (mem_keep.mp (h x hx)).1)
    fun h x hx => (mem_keep.mp (h x hx)).1⟩

/-- `q` has four fields and there are six or more: then there are six with those of `q` and any one other. -/
theorem six_with (hx : xs.Nodup) (h₆ : 6 ≤ xs.length) (hq : q.Nodup) (h₄ : q.length = 4) {z : α}
    (hz : z ∈ xs) (no : z ∉ q) : ∃ ys : List α, ys.Nodup ∧ ys.length = 6 ∧ (∀ x ∈ q, x ∈ ys) ∧ z ∈ ys ∧ ∀ y ∈ ys, y ∈ q ∨ y ∈ xs := by
  have : ¬ ∀ y ∈ xs, y ∈ z :: q := fun h => by
    have := length_le_of_nodup hx h
    rw [List.length_cons] at this
    omega
  match e : xs.filter fun y => !(z :: q).elem y with
  | [] =>
    refine (this fun y hy => Decidable.byContradiction fun c => ?_).elim
    have : y ∈ xs.filter fun y => !(z :: q).elem y := List.mem_filter.mpr ⟨hy, by
      cases c' : (z :: q).elem y with
      | false => rfl
      | true => exact (c (List.elem_iff.mp c')).elim⟩
    rw [e] at this; cases this
  | y :: _ =>
    obtain ⟨hy, c⟩ := List.mem_filter.mp (e ▸ List.mem_cons_self : y ∈ xs.filter fun y => !(z :: q).elem y)
    have c : y ∉ z :: q := fun h => by rw [List.elem_iff.mpr h] at c; cases c
    exact ⟨y :: z :: q, List.nodup_cons.mpr ⟨c, List.nodup_cons.mpr ⟨no, hq⟩⟩, by
      rw [List.length_cons, List.length_cons, h₄], fun x hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx),
      List.mem_cons_of_mem _ List.mem_cons_self, fun x hx => (List.mem_cons.mp hx).elim (fun e => .inr (e ▸ hy)) fun hx =>
        (List.mem_cons.mp hx).elim (fun e => .inr (e ▸ hz)) .inl⟩

/-- **The face with one list left.** Without a field that `p` has and `q` hasn't, `q` is the only extra list. The empty tail
is still there. -/
theorem one_face (S : Rest.Surplus ws xs [p, q]) (hx : xs.Nodup) (op : ∀ x ∈ p, x ∈ xs) (oq : ∀ x ∈ q, x ∈ xs) {a : α}
    (hp : a ∈ p) (hq : a ∉ q) :
    Rest.Surplus (keep (without a xs) ws) (without a xs) [q] := by
  have := S.keep hx (ys := without a xs) (hx.sublist List.filter_sublist) fun y hy => (mem_without.mp hy).1
  rwa [Rest.two_left op oq a, ite_eq_left hp, ite_eq_right hq] at this

end Single

end Cleap.Trace.Obs.FieldsEnv
