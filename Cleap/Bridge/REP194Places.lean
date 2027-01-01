import Cleap.Bridge.REP191Pair

/-!
# Cleap.Bridge.REP194Places: how a list of three fields and one of five lie to each other (step REP194)

doc/TASK-LEAN-AFTER-1570.md (#1635), "REP194"; results in doc/reports/REPORT-REP194.md. A client needs this file only for the condition.

* **`placed p q`**: the fields of `p` that `q` has stand together at one end of `q`. If all three are there, they come in the order of `p`,
  turned round, or backwards. If just two are, they are the first two of `p` at the front of `q`, or the last two at its end, in any order.
* `placed_iff`: the same with the parts of `q`.
* **`placed_label`**: only the relative positions count. `survivors`: the twelve lists for which it holds, in the names that `p` gives.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Two

open Absent (pos Word)

section
variable {α : Type} [DecidableEq α]

/-- Three fields in their order, turned round, or backwards: all orders but those that exchange two neighbours. -/
def orders (a b c : α) : List (List α) := [[a, b, c], [b, c, a], [c, a, b], [c, b, a]]

/-- **The condition.** `q` has five fields. -/
def placed : List α → List α → Bool
  | [a, b, c], q => decide (q.take 3 ∈ orders a b c) || decide (q.drop 2 ∈ orders a b c) ||
      decide (c ∉ q ∧ q.take 2 ∈ [[a, b], [b, a]]) || decide (a ∉ q ∧ q.drop 3 ∈ [[b, c], [c, b]])
  | _, _ => false

/-- **The same with the parts of `q`.** -/
theorem placed_iff {a b c : α} {q : List α} (h : q.length = 5) : placed [a, b, c] q = true ↔
    (∃ s ∈ orders a b c, ∃ r, q = s ++ r ∨ q = r ++ s) ∨ (c ∉ q ∧ ∃ s ∈ [[a, b], [b, a]], ∃ r, q = s ++ r) ∨
      (a ∉ q ∧ ∃ s ∈ [[b, c], [c, b]], ∃ r, q = r ++ s) := by
  have three : ∀ s ∈ orders a b c, s.length = 3 := by
    simp only [orders, List.forall_mem_cons]; exact ⟨rfl, rfl, rfl, rfl, nofun⟩
  have two {x y : α} : ∀ s ∈ [[x, y], [y, x]], s.length = 2 := by
    simp only [List.forall_mem_cons]; exact ⟨rfl, rfl, nofun⟩
  have front {n : Nat} {l : List (List α)} (hl : ∀ s ∈ l, s.length = n) : q.take n ∈ l ↔ ∃ s ∈ l, ∃ r, q = s ++ r :=
    ⟨fun h => ⟨_, h, q.drop n, (List.take_append_drop n q).symm⟩, fun ⟨s, hs, r, e⟩ => by rw [e, List.take_left' (hl s hs)]; exact hs⟩
  have last {n : Nat} {l : List (List α)} (hl : ∀ s ∈ l, s.length + n = 5) : q.drop n ∈ l ↔ ∃ s ∈ l, ∃ r, q = r ++ s :=
    ⟨fun h => ⟨_, h, q.take n, (List.take_append_drop n q).symm⟩, fun ⟨s, hs, r, e⟩ => by
      have := hl s hs
      have k := congrArg List.length e
      rw [List.length_append] at k
      rw [e, List.drop_left' (by omega)]; exact hs⟩
  show (decide _ || decide _ || decide _ || decide _) = true ↔ _
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff,
    front three, last fun s hs => by rw [three s hs], front two, last fun s hs => by rw [two s hs]]
  constructor
  · rintro (((⟨s, hs, r, e⟩ | ⟨s, hs, r, e⟩) | h) | h)
    · exact .inl ⟨s, hs, r, .inl e⟩
    · exact .inl ⟨s, hs, r, .inr e⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rintro (⟨s, hs, r, e | e⟩ | h | h)
    · exact .inl (.inl (.inl ⟨s, hs, r, e⟩))
    · exact .inl (.inl (.inr ⟨s, hs, r, e⟩))
    · exact .inl (.inr h)
    · exact .inr h

/-! ## Only the relative positions count -/

/-- The fields in the order of their labels. -/
def named (p q : List α) : List α := p ++ q.filter fun y => !decide (y ∈ p)

/-- Different names for different fields change nothing. -/
theorem placed_map {β : Type} [DecidableEq β] {f : α → β} {p q : List α} (hf : ∀ x ∈ p ++ q, ∀ y ∈ p ++ q, f x = f y → x = y) :
    placed (p.map f) (q.map f) = placed p q := by
  match p with
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => rfl
  | [a, b, c] =>
    have same {u v : List α} (hu : ∀ x ∈ u, x ∈ [a, b, c] ++ q) (hv : ∀ x ∈ v, x ∈ [a, b, c] ++ q) : u.map f = v.map f ↔ u = v :=
      ⟨Rest.names_inj hf hu hv, congrArg _⟩
    have mem {u : List α} {l : List (List α)} (hu : ∀ x ∈ u, x ∈ [a, b, c] ++ q) (hl : ∀ v ∈ l, ∀ x ∈ v, x ∈ [a, b, c] ++ q) :
        u.map f ∈ l.map (List.map f) ↔ u ∈ l := by
      rw [List.mem_map]
      exact ⟨fun ⟨v, hv, e⟩ => (same (hl v hv) hu).mp e ▸ hv, fun h => ⟨u, h, rfl⟩⟩
    have ma : a ∈ [a, b, c] ++ q := .head _
    have mb : b ∈ [a, b, c] ++ q := .tail _ (.head _)
    have mc : c ∈ [a, b, c] ++ q := .tail _ (.tail _ (.head _))
    have mq {x : α} (h : x ∈ q) : x ∈ [a, b, c] ++ q := List.mem_append_right _ h
    have t (n : Nat) : ∀ x ∈ q.take n, x ∈ [a, b, c] ++ q := fun x h => mq (List.mem_of_mem_take h)
    have d (n : Nat) : ∀ x ∈ q.drop n, x ∈ [a, b, c] ++ q := fun x h => mq (List.mem_of_mem_drop h)
    have hd {x : α} (hx : x ∈ [a, b, c] ++ q) : f x ∈ q.map f ↔ x ∈ q := by
      rw [List.mem_map]
      exact ⟨fun ⟨y, hy, e⟩ => hf y (mq hy) x hx e ▸ hy, fun h => ⟨x, h, rfl⟩⟩
    have o : ∀ v ∈ orders a b c, ∀ x ∈ v, x ∈ [a, b, c] ++ q := by
      simp only [orders, List.forall_mem_cons]
      exact ⟨⟨ma, mb, mc, nofun⟩, ⟨mb, mc, ma, nofun⟩, ⟨mc, ma, mb, nofun⟩, ⟨mc, mb, ma, nofun⟩, nofun⟩
    have two {x y : α} (hx : x ∈ [a, b, c] ++ q) (hy : y ∈ [a, b, c] ++ q) : ∀ v ∈ [[x, y], [y, x]], ∀ z ∈ v, z ∈ [a, b, c] ++ q := by
      simp only [List.forall_mem_cons]
      exact ⟨⟨hx, hy, nofun⟩, ⟨hy, hx, nofun⟩, nofun⟩
    show (decide ((q.map f).take 3 ∈ (orders a b c).map (List.map f)) || decide ((q.map f).drop 2 ∈ (orders a b c).map (List.map f)) ||
      decide (f c ∉ q.map f ∧ (q.map f).take 2 ∈ [[a, b], [b, a]].map (List.map f)) ||
      decide (f a ∉ q.map f ∧ (q.map f).drop 3 ∈ [[b, c], [c, b]].map (List.map f))) = _
    rw [← List.map_take, ← List.map_take, ← List.map_drop, ← List.map_drop, decide_eq_decide.mpr (mem (t 3) o),
      decide_eq_decide.mpr (mem (d 2) o), decide_eq_decide.mpr (and_congr (not_congr (hd mc)) (mem (t 2) (two ma mb))),
      decide_eq_decide.mpr (and_congr (not_congr (hd ma)) (mem (d 3) (two mb mc)))]
    rfl

/-- **The condition is about the relative positions**: `0, 1, 2` and the label of `q` stand for `p` and `q`. -/
theorem placed_label {p q : List α} (hp : p.Nodup) (l : p.length = 3) : placed [0, 1, 2] (label p q) = placed p q := by
  have e : [0, 1, 2] = p.map fun x => pos x (named p q) := by
    refine Eq.trans ?_ (List.map_congr_left fun x hx => (pos_append _ hx).symm)
    have := ((List.map_congr_left fun x _ => (Nat.zero_add _).symm).trans (Absent.pos_list hp) : p.map (pos · p) = _)
    rw [this, l]; rfl
  rw [e]
  refine placed_map (f := fun x => pos x (named p q)) fun x hx y hy e => ?_
  have all : ∀ z ∈ p ++ q, z ∈ named p q := fun z hz => by
    by_cases c : z ∈ p
    · exact List.mem_append_left _ c
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨(List.mem_append.mp hz).resolve_left c, by rw [decide_eq_false c]; rfl⟩)
  exact Absent.pos_inj (all x hx) (all y hy) e

end

/-- **The twelve lists that are placed so**, in the names that `p` gives: four with two of its fields, eight with all three. -/
def survivors : List Word := [[0, 1, 3, 4, 5], [1, 0, 3, 4, 5], [3, 4, 5, 1, 2], [3, 4, 5, 2, 1],
  [0, 1, 2, 3, 4], [1, 2, 0, 3, 4], [2, 0, 1, 3, 4], [2, 1, 0, 3, 4], [3, 4, 0, 1, 2], [3, 4, 1, 2, 0], [3, 4, 2, 0, 1], [3, 4, 2, 1, 0]]

end Cleap.Trace.Obs.FieldsEnv.Two
