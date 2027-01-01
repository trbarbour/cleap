import Cleap.Bridge.REP194Places
import Cleap.Tests.REP150Six
import Cleap.Tests.REP194Search

/-!
# Cleap.Tests.REP194Five: a field that two absent lists lack, with three and five fields (step REP194)

doc/TASK-LEAN-AFTER-1570.md (#1635), "REP194"; results in doc/reports/REPORT-REP194.md. This module uses `Cleap.Bridge.REP194Places` as
another study would. A table for six fields lacks just `p` and `q`, with three fields and five.

* **`where_`**: then `placed p q` holds, so the fields of `p` that `q` has stand together at one end of `q`. The searches of `REP194Search` are
  for this. `two_common`, `three_common`: the same in the wording of steps REP191 to REP194, with four lists and eight.
* **`there_is`**: and whenever `placed p q` holds, there is such a table. So the condition is exact, `exactly`.
* **`seven`**: a field that just two of the absent lists of a table for seven fields lack.
* Controls: `counted`: 120 lists, 64 classes, twelve that are left. `without_one`: each search is needed. `five_fields`: with five fields the condition
  fails. `wrong_step`, `wrong_list`, `wrong_lesson`: what the kernel refuses.
-/

namespace Cleap.Tests.REP194

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Reuse Open Two
open Absent (Word pos)

attribute [-instance] Fin.instLinearOrderPackage

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## Which lists fit -/

theorem two_common : Only 3 5 2 (survivors.take 4) := only_of (by decide) (by decide +kernel) searched_none

theorem three_common : Only 3 5 3 (survivors.drop 4) := only_of (by decide) (by decide +kernel) searched_none

theorem survivors_placed : ∀ u ∈ survivors, placed [0, 1, 2] u = true := by decide

section
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q : List α}

/-- **If a table for six fields lacks just a list `p` of three fields and a list `q` of five, then `placed p q`.** -/
theorem where_ (S : Lacks ws [p, q] xs) (hx : xs.Nodup) (h₆ : xs.length = 6) (hp : p.Nodup) (hq : q.Nodup) (op : ∀ x ∈ p, x ∈ xs)
    (oq : ∀ x ∈ q, x ∈ xs) (lp : p.length = 3) (lq : q.length = 5) : placed p q = true := by
  have few : common p q ≤ 3 := by
    rw [← lp]
    exact length_le_of_nodup (hq.sublist List.filter_sublist) fun x h => of_decide_eq_true (List.mem_filter.mp h).2
  have many : 2 ≤ common p q := by
    have s : common p q + (q.filter fun x => !decide (x ∈ p)).length = q.length := Rest.split_length _ _
    have l : (p ++ q.filter fun x => !decide (x ∈ p)).length ≤ xs.length := by
      refine length_le_of_nodup (List.nodup_append.mpr ⟨hp, hq.sublist List.filter_sublist, fun x h y h' e => ?_⟩) fun x h =>
        (List.mem_append.mp h).elim (op x) fun h => oq x (List.mem_filter.mp h).1
      have := (List.mem_filter.mp h').2
      rw [← e, decide_eq_true h] at this
      cases this
    rw [List.length_append] at l
    omega
  rw [← placed_label hp lp]
  rcases (by omega : common p q = 2 ∨ common p q = 3) with e | e
  · exact survivors_placed _ (List.mem_of_mem_take (two_common α ws xs p q hx h₆ hp hq op oq S lp lq e))
  · exact survivors_placed _ (List.mem_of_mem_drop (three_common α ws xs p q hx h₆ hp hq op oq S lp lq e))

end

/-! ## Each of them is there -/

/-- **The twelve lists.** Step REP150 has tables for six of them, and the other six are these read backwards. -/
theorem possible : ∀ u ∈ survivors, ∃ ws, Lacks ws [[0, 1, 2], u] (List.range 6) := by
  have go : ∀ u ∈ REP150.models.map (·.1), ∃ ws, Lacks ws [[0, 1, 2], u] (List.range 6) := fun _ h => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
    exact ⟨_, REP150.possible m hm⟩
  intro u hu
  rcases (by decide : ∀ u ∈ survivors, u ∈ REP150.models.map (·.1) ∨ ∃ t < 12, turn t u ∈ REP150.models.map (·.1)) u hu with h | ⟨t, ht, h⟩
  · exact go u h
  · obtain ⟨ws, S⟩ := go _ h
    have := lacks_turn (undo_lt ht) S
    rw [undo_turn ht] at this
    exact ⟨_, this⟩

theorem only_twelve : ∀ u ∈ cases 3 5 2 ++ cases 3 5 3, placed [0, 1, 2] u = survivors.contains u := by decide +kernel

section
variable {α : Type} [DecidableEq α] {xs p q : List α}

/-- One of the twelve tables with any six fields. -/
theorem table_of {a b c d e g : α} (ho : [a, b, c, d, e, g].Nodup) (hm : ∀ x, x ∈ [a, b, c, d, e, g] ↔ x ∈ xs) {u : Word} (hu : u ∈ survivors) :
    ∃ ws, Lacks ws [[a, b, c], u.map ([a, b, c, d, e, g].getD · a)] xs := by
  obtain ⟨ws, S⟩ := possible u hu
  have small : ∀ u ∈ survivors, ∀ x ∈ u, x ∈ List.range 6 := by decide
  exact ⟨_, (S.rename (f := ([a, b, c, d, e, g].getD · a)) (fun i hi j hj k => by
    have hi : i < [a, b, c, d, e, g].length := List.mem_range.mp hi
    have hj : j < [a, b, c, d, e, g].length := List.mem_range.mp hj
    rw [← List.getElem_eq_getD (h := hi), ← List.getElem_eq_getD (h := hj)] at k
    exact ho.getElem_inj.mp k) (List.forall_mem_cons.mpr ⟨by decide, List.forall_mem_singleton.mpr (small u hu)⟩)).congr hm⟩

/-- **Whenever `placed p q` holds, there is a table that lacks just `p` and `q`.** -/
theorem there_is (hx : xs.Nodup) (h₆ : xs.length = 6) (hp : p.Nodup) (hq : q.Nodup) (op : ∀ x ∈ p, x ∈ xs)
    (oq : ∀ x ∈ q, x ∈ xs) (lp : p.length = 3) (lq : q.length = 5) (h : placed p q = true) : ∃ ws, Lacks ws [p, q] xs := by
  match p, lp with
  | [a, b, c], _ =>
  -- the fields of `p`, then the other ones of `q`, then the rest
  have go {r : List α} (hr : r.Nodup) (or : ∀ x ∈ r, x ∈ xs) (no : ∀ x ∈ [a, b, c], ∀ y ∈ r, x ≠ y) :
      ∃ l, ([a, b, c] ++ r ++ l).Nodup ∧ (∀ x, x ∈ [a, b, c] ++ r ++ l ↔ x ∈ xs) ∧ r.length + l.length = 3 := by
    have n : ([a, b, c] ++ r).Nodup := List.nodup_append.mpr ⟨hp, hr, no⟩
    have o : ∀ x ∈ [a, b, c] ++ r, x ∈ xs := fun x h => (List.mem_append.mp h).elim (op x) (or x)
    have out {x : α} (h : x ∈ xs.filter fun x => !decide (x ∈ [a, b, c] ++ r)) : x ∈ xs ∧ x ∉ [a, b, c] ++ r := by
      have h := List.mem_filter.mp h
      exact ⟨h.1, by have h := h.2; rwa [Bool.not_eq_true', decide_eq_false_iff_not] at h⟩
    have n' : ([a, b, c] ++ r ++ xs.filter fun x => !decide (x ∈ [a, b, c] ++ r)).Nodup :=
      List.nodup_append.mpr ⟨n, hx.sublist List.filter_sublist, fun x h y h' e => (out h').2 (e ▸ h)⟩
    have m : ∀ x, x ∈ [a, b, c] ++ r ++ (xs.filter fun x => !decide (x ∈ [a, b, c] ++ r)) ↔ x ∈ xs := fun x => by
      refine ⟨fun h => (List.mem_append.mp h).elim (o x) fun h => (out h).1, fun h => ?_⟩
      by_cases c : x ∈ [a, b, c] ++ r
      · exact List.mem_append_left _ c
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨h, by rw [decide_eq_false c]; rfl⟩)
    refine ⟨_, n', m, ?_⟩
    have := Nat.le_antisymm (length_le_of_nodup n' fun x h => (m x).mp h) (length_le_of_nodup hx fun x h => (m x).mpr h)
    rw [List.length_append, List.length_append, h₆] at this
    exact Nat.add_left_cancel (n := 3) ((Nat.add_assoc ..).symm.trans this)
  -- three common fields
  have all {s r : List α} (hs : s ∈ Two.orders a b c) (hn : (s ++ r).Nodup) (or : ∀ x ∈ r, x ∈ xs) (l : (s ++ r).length = 5) :
      (∃ ws, Lacks ws [[a, b, c], s ++ r] xs) ∧ ∃ ws, Lacks ws [[a, b, c], r ++ s] xs := by
    have ls : s.length = 3 ∧ ∀ x ∈ [a, b, c], x ∈ s := by
      simp only [Two.orders, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp
    obtain ⟨n₁, n₂, no⟩ := List.nodup_append.mp hn
    obtain ⟨l', n, m, k⟩ := go n₂ or fun x hx y hy => no x (ls.2 x hx) y hy
    rw [List.length_append, ls.1] at l
    match r, (by omega : r.length = 2), l', (by omega : l'.length = 1) with
    | [d, e], _, [g], _ =>
      simp only [Two.orders, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl
      · exact ⟨table_of (u := [0, 1, 2, 3, 4]) n m (by decide), table_of (u := [3, 4, 0, 1, 2]) n m (by decide)⟩
      · exact ⟨table_of (u := [1, 2, 0, 3, 4]) n m (by decide), table_of (u := [3, 4, 1, 2, 0]) n m (by decide)⟩
      · exact ⟨table_of (u := [2, 0, 1, 3, 4]) n m (by decide), table_of (u := [3, 4, 2, 0, 1]) n m (by decide)⟩
      · exact ⟨table_of (u := [2, 1, 0, 3, 4]) n m (by decide), table_of (u := [3, 4, 2, 1, 0]) n m (by decide)⟩
  -- just two
  have two {x y z : α} {s r : List α} (hz : ∀ v ∈ [a, b, c], v = z ∨ v = x ∨ v = y) (hs : s ∈ [[x, y], [y, x]]) (hn : (s ++ r).Nodup)
      (or : ∀ x ∈ r, x ∈ xs) (l : (s ++ r).length = 5) (nz : z ∉ r) :
      ∃ d e g, r = [d, e, g] ∧ [a, b, c, d, e, g].Nodup ∧ ∀ x, x ∈ [a, b, c, d, e, g] ↔ x ∈ xs := by
    have ls : s.length = 2 ∧ x ∈ s ∧ y ∈ s := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> simp
    obtain ⟨n₁, n₂, no⟩ := List.nodup_append.mp hn
    obtain ⟨l', n, m, k⟩ := go n₂ or fun v hv w hw e => by
      rcases hz v hv with rfl | rfl | rfl
      · exact nz (e ▸ hw)
      · exact no _ ls.2.1 w hw e
      · exact no _ ls.2.2 w hw e
    rw [List.length_append, ls.1] at l
    match r, (by omega : r.length = 3), l', (by omega : l'.length = 0) with
    | [d, e, g], _, [], _ => exact ⟨d, e, g, rfl, n, m⟩
  rcases (placed_iff lq).mp h with ⟨s, hs, r, rfl | rfl⟩ | ⟨no, s, hs, r, rfl⟩ | ⟨no, s, hs, r, rfl⟩
  · exact (all hs hq (fun x hx => oq x (List.mem_append_right _ hx)) lq).1
  · exact (all hs (List.perm_append_comm.nodup_iff.mp hq) (fun x hx => oq x (List.mem_append_left _ hx))
      (by rw [List.length_append, Nat.add_comm, ← List.length_append]; exact lq)).2
  · obtain ⟨d, e, g, rfl, n, m⟩ := two (z := c) (by simp) hs hq (fun x hx => oq x (List.mem_append_right _ hx)) lq
      fun h => no (List.mem_append_right _ h)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact table_of (u := [0, 1, 3, 4, 5]) n m (by decide)
    · exact table_of (u := [1, 0, 3, 4, 5]) n m (by decide)
  · obtain ⟨d, e, g, rfl, n, m⟩ := two (z := a) (by simp) hs (List.perm_append_comm.nodup_iff.mp hq)
      (fun x hx => oq x (List.mem_append_left _ hx)) (by rw [List.length_append, Nat.add_comm, ← List.length_append]; exact lq)
      fun h => no (List.mem_append_left _ h)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact table_of (u := [3, 4, 5, 1, 2]) n m (by decide)
    · exact table_of (u := [3, 4, 5, 2, 1]) n m (by decide)

/-- **The condition is exact.** -/
theorem exactly (hx : xs.Nodup) (h₆ : xs.length = 6) (hp : p.Nodup) (hq : q.Nodup) (op : ∀ x ∈ p, x ∈ xs)
    (oq : ∀ x ∈ q, x ∈ xs) (lp : p.length = 3) (lq : q.length = 5) : (∃ ws, Lacks ws [p, q] xs) ↔ placed p q = true :=
  ⟨fun ⟨_, S⟩ => where_ S hx h₆ hp hq op oq lp lq, there_is hx h₆ hp hq op oq lp lq⟩

/-! ## Seven fields -/

/-- **A field that just two of the absent lists lack**, in a table for seven fields: if these have three fields and five, the fields that they
share stand together at one end of the longer one, as `placed` says. -/
theorem seven {ws rs : List (List α)} (E : Rest.Lists.Extras ws xs rs) (hn : xs.Nodup) (h₇ : xs.length = 7) (ne : ∀ r ∈ rs, r ≠ []) {x : α}
    (hx : x ∈ xs) (h : Rest.left x rs = [p, q]) (lp : p.length = 3) (lq : q.length = 5) : placed p q = true := by
  have mp : p ∈ Rest.left x rs := h ▸ .head _
  have mq : q ∈ Rest.left x rs := h ▸ .tail _ (.head _)
  have over {r : List α} (h : r ∈ Rest.left x rs) : ∀ y ∈ r, y ∈ without x xs := fun y hy =>
    mem_without.mpr ⟨(E.clean r (Rest.mem_left.mp h).1).2 y hy, fun e => (Rest.mem_left.mp h).2 (e ▸ hy)⟩
  exact where_ (face E hn ne h) (hn.sublist List.filter_sublist) (Nat.succ.inj ((without_length hn hx).trans h₇))
    (E.clean p (Rest.mem_left.mp mp).1).1 (E.clean q (Rest.mem_left.mp mq).1).1 (over mp) (over mq) lp lq

end

/-! ## Controls -/

/-- **120 lists**, 60 with two common fields and 60 with three. Reading backwards leaves 64 classes, and the searches are for 58 of them. -/
theorem counted : (cases 3 5 2).length = 60 ∧ (cases 3 5 3).length = 60 ∧ searched.length = 58 ∧
    ((cases 3 5 2 ++ cases 3 5 3).filter fun u => (Two.turns 3 u).any fun v => searched.any (Absent.same v)).length = 108 := by decide +kernel

/-- **Each search is needed**: its list isn't one of the twelve, and none of the other searches is for it or for its other names. -/
theorem without_one : (searched.all fun u => !survivors.any (Absent.same u) && !(Two.turns 3 u).any fun v => (searched.erase u).any (Absent.same v)) =
    true := by decide +kernel

/-- **Five fields are too few**: `0, 1, 2` and `0, 2, 1, 3, 4` aren't placed so, and there is a table for five fields that lacks just these. -/
theorem five_fields : placed [0, 1, 2] [0, 2, 1, 3, 4] = false ∧ ∃ ws, Lacks ws [[0, 1, 2], [0, 2, 1, 3, 4]] (List.range 5) :=
  ⟨by decide, _, REP150.lacksAll_iff (n :=
    0x400040014000000000002010200000000008000810000000000020000000000000000000000000008000400042800000000000804080000000002000204000000000008000000000000000000000000002000100010a000000000080008500000000008000420000000000000002000000000000000000000008000400042800000000020002140000000000000206000000000000000800000000000000000000002000100010a0000000000800085000000000080008180000000004000215) (by decide +kernel)⟩

/-- **The condition by example**: the letters `x, y, z` in this order, turned round and backwards, but not with two neighbours exchanged. -/
theorem examples : placed ['x', 'y', 'z'] ['y', 'z', 'x', 'u', 'v'] = true ∧ placed ['x', 'y', 'z'] ['u', 'v', 'z', 'y', 'x'] = true ∧
    placed ['x', 'y', 'z'] ['y', 'x', 'z', 'u', 'v'] = false ∧ placed ['x', 'y', 'z'] ['u', 'x', 'y', 'z', 'v'] = false ∧
    placed ['x', 'y', 'z'] ['y', 'x', 'u', 'v', 'w'] = true ∧ placed ['x', 'y', 'z'] ['y', 'z', 'u', 'v', 'w'] = false := by decide

/-- A lesson alone: eight words, two lists and four steps. It is one of `REP194Lessons`. -/
def few : List Nat := [5, 9, 132, 687, 752, 982, 1078, 1143]
def its : List Nat := [21, 983]
def four : List Nat := [832, 1354, 3048, 2682]

/-- The kernel's check of a lesson by itself, with the lists as one number. -/
noncomputable def alone (ws qs steps : List Nat) : Bool :=
  (course (fun _ => (ws ++ 0 :: qs ++ [0]).foldr (fun d n => n * 2048 + d) 1) fun _ => Shared.together qs).teach 0 1 steps

/-- **A certificate without one of its steps is refused.** -/
theorem wrong_step : alone few its four = true ∧ ((List.range 4).all fun i => !alone few its (four.eraseIdx i)) = true := by decide +kernel

/-- **So is one that takes in a list with which the words can stand**, and one without the words. These two lists are among the twelve. The
certificate would hold for the other ten, since these eight words rule them out as well. -/
theorem wrong_list : ([[0, 1, 2, 3, 4], [1, 2, 0, 3, 4]].all fun u => !alone few (code REP150.S₆ u :: its) four) = true ∧ alone [] its four = false := by decide +kernel

/-- **A lesson can't use itself.** An odd number is the use of a lesson, here of the first one. -/
theorem wrong_lesson : alone few its [1] = false := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP194.where_' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms where_

/-- info: 'Cleap.Tests.REP194.there_is' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms there_is

/-- info: 'Cleap.Tests.REP194.exactly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exactly

/-- info: 'Cleap.Tests.REP194.seven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seven

/-- info: 'Cleap.Tests.REP194.five_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms five_fields

/-- info: 'Cleap.Tests.REP194.wrong_step' depends on axioms: [propext] -/
#guard_msgs in #print axioms wrong_step

end Cleap.Tests.REP194
