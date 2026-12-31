import Cleap.Bridge.REP111One
import Cleap.Bridge.REP175Lists

/-!
# Cleap.Bridge.REP185Short: short absent lists beside the empty one (step REP185)

doc/TASK-LEAN-AFTER-1508.md; doc/REVIEW-LEAN-AFTER-1508.md; results in doc/reports/REPORT-REP185.md. A table of tails has the empty list
and some absent lists `ss` as its extra lists (`Extras`, step REP175). Nothing here fixes the number of fields.

* **`lone_in`**: some fields such that `a` is the only absent list in them. The tails with these fields only are a table whose extra
  lists are the empty one and `a`.
* **`three`**: an absent list with three fields isn't alone: another absent list has no other fields.
* **`same_two`**: two absent lists don't have the same two fields.
* **`Short`**, `tests`, **`tests_iff`**: these two and a third condition (step REP185's `common_two`, in Cleap/Tests/REP185Empty.lean) on
  lists, and the same for the rows of a pattern. `Short.perm`: the order of the lists doesn't matter.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Rest.Lists

open Cleap.Trace.Obs.FieldsEnv.Bij

variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs ys : List α} {ss : List (List α)} {a b : List α}

/-! ## Some of the fields -/

/-- **If `a` is the only absent list with fields of `ys` alone**, the tails with fields of `ys` alone have the empty list and `a` as their
extra lists. -/
theorem lone_in (E : Extras ws xs ([] :: ss)) (hx : xs.Nodup) (hy : ys.Nodup) (sub : ∀ y ∈ ys, y ∈ xs) (h₀ : ys ≠ [])
    (p : (keep ys ss).Perm [a]) (ne : a ≠ []) : Lone a ys (· ∈ (keep ys ws).erase []) := by
  have ha : a ∈ ss ∧ ∀ x ∈ a, x ∈ ys := mem_keep.mp (p.mem_iff.mpr (.head _))
  have S := E.surplus.keep hx hy sub
  rw [show keep ys ([] :: ss) = [] :: keep ys ss from rfl] at S
  exact lone_of (S.reorder ((p.cons _).trans (.swap ..))) hy h₀ (E.distinct.sublist List.filter_sublist)
    ⟨(E.clean a (.tail _ ha.1)).1, ha.2⟩ fun h => E.absent a (.tail _ ha.1) ne (mem_keep.mp h).1

/-- The absent lists within `a`: at least `a` itself. If they are not more, they are `a` alone. -/
theorem alone (ha : a ∈ ss) (l : (keep a ss).length < 2) : (keep a ss).Perm [a] := by
  have h : a ∈ keep a ss := mem_keep.mpr ⟨ha, fun _ h => h⟩
  match e : keep a ss, h, l with
  | [b], h, _ => rw [List.mem_singleton.mp h]
  | _ :: _ :: _, _, l => exact absurd l (Nat.not_lt.mpr (Nat.le_add_left ..))

/-- **An absent list with three fields isn't alone** among them (step REP111's `not_three`). -/
theorem three (E : Extras ws xs ([] :: ss)) (hx : xs.Nodup) (ha : a ∈ ss) (h₃ : a.length = 3) : 2 ≤ (keep a ss).length := by
  refine Nat.le_of_not_lt fun l => ?_
  have c := E.clean a (.tail _ ha)
  match a, h₃ with
  | [x, y, z], _ =>
    exact (lone_in E hx c.1 c.2 (List.cons_ne_nil _ _) (alone ha l) (List.cons_ne_nil _ _)).not_three c.1 (fun _ h => h) rfl

/-- **An absent list with two fields is alone** among them. Without one of its fields three tails would be needed, and there are two. -/
theorem same_two (E : Extras ws xs ([] :: ss)) (hx : xs.Nodup) (ha : a ∈ ss) (h₂ : a.length = 2) (long : ∀ b ∈ ss, 2 ≤ b.length) :
    (keep a ss).length ≤ 1 := by
  refine Nat.le_of_not_lt fun l => ?_
  have ca := E.clean a (.tail _ ha)
  match a, h₂ with
  | [x, y], _ =>
    have ne : x ≠ y := fun e => (List.nodup_cons.mp ca.1).1 (e ▸ .head _)
    have S := (E.surplus.keep hx ca.1 ca.2).all x (.head _)
    have two {w : List α} (hw : w.Nodup) (o : ∀ t ∈ w, t ∈ [x, y]) (h : 2 ≤ w.length) : without x w = [y] := by
      have yx := ne.symm
      match w, h with
      | [s, t], _ =>
        have st : s ≠ t := fun e => (List.nodup_cons.mp hw).1 (e ▸ .head _)
        have hs := o s (.head _)
        have ht := o t (.tail _ (.head _))
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ht
        rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
        · exact (st rfl).elim
        · rw [without_same, without_other yx]; rfl
        · rw [without_other yx, without_same]; rfl
        · exact (st rfl).elim
      | s :: t :: r :: w, _ =>
        have := length_le_of_nodup hw o
        exact absurd this (by simp only [List.length_cons, List.length_nil]; omega)
    -- the tails that give `y`
    have n := S.countP_eq fun u => decide (u = [y])
    rw [List.countP_append, List.countP_map, List.countP_map] at n
    have big : 2 ≤ (keep [x, y] ([] :: ss)).countP ((fun u => decide (u = [y])) ∘ without x) := by
      refine Nat.le_trans l (Nat.le_trans (Nat.le_of_eq ?_) (List.Sublist.countP_le (List.sublist_cons_self [] (keep [x, y] ss))))
      refine (List.countP_eq_length.mpr fun b hb => ?_).symm
      obtain ⟨hb, o⟩ := mem_keep.mp hb
      exact decide_eq_true (two (E.clean b (.tail _ hb)).1 o (long b hb))
    have one : 1 ≤ (Extra.targets [x, y] x).countP fun u => decide (u = [y]) := by
      refine List.countP_pos_iff.mpr ⟨[y], Extra.mem_targets.mpr ⟨List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩, fun t h => ?_⟩,
        decide_eq_true rfl⟩
      rw [List.mem_singleton.mp h]
      exact ⟨.tail _ (.head _), ne.symm⟩
    have few : (keep [x, y] ws).countP ((fun u => decide (u = [y])) ∘ without x) ≤ 2 := by
      rw [List.countP_eq_length_filter]
      refine length_le_of_nodup (xs := [[y], [y, x]]) ((E.distinct.sublist List.filter_sublist).sublist List.filter_sublist) fun w hw => ?_
      obtain ⟨hw, e⟩ := List.mem_filter.mp hw
      have e : without x w = [y] := of_decide_eq_true e
      obtain ⟨hw, o⟩ := mem_keep.mp hw
      rcases Lone.from_one (E.surplus.nodup w hw) e with rfl | rfl | rfl
      · exact .head _
      · exact (E.absent _ (.tail _ ha) (List.cons_ne_nil _ _) hw).elim
      · exact .tail _ (.head _)
    omega

/-! ## The three tests, on lists and on patterns -/

/-- **What `three`, `same_two` and `common_two` say.** -/
structure Short (ss : List (List α)) : Prop where
  three : ∀ a ∈ ss, a.length = 3 → 2 ≤ (keep a ss).length
  two : ∀ a ∈ ss, a.length = 2 → (keep a ss).length ≤ 1
  common : ∀ a ∈ ss, a.length = 2 → (∀ b ∈ ss, ∀ x ∈ a, x ∈ b) → 2 ≤ (ss.filter fun b => Nat.ble 3 b.length).length →
    ∀ c ∈ ss, c.length ≤ 3

/-- Are all fields of the row `r` in the row `s`? -/
def within (r s : List Bool) : Bool := (List.zipWith (fun a b => !a || b) r s).all id

theorem within_row (ys : List α) (h : ∀ x ∈ a, x ∈ ys) : within (row ys a) (row ys b) = true ↔ ∀ x ∈ a, x ∈ b := by
  unfold within row
  rw [List.zipWith_map, List.zipWith_self, List.all_map, List.all_eq_true]
  have one (x : α) : (!decide (x ∈ a) || decide (x ∈ b)) = true ↔ (x ∈ a → x ∈ b) := by
    by_cases ha : x ∈ a
    · rw [decide_eq_true ha]; exact decide_eq_true_iff.trans ⟨fun h _ => h, fun h => h ha⟩
    · rw [decide_eq_false ha]; exact ⟨fun _ h => (ha h).elim, fun _ => rfl⟩
  exact ⟨fun H x hx => (one x).mp (H x (h x hx)) hx, fun H x _ => (one x).mpr (H x)⟩

/-- The three tests, for the rows of a pattern. -/
def test₁ (R : List (List Bool)) : Bool := R.all fun r => !Nat.beq (many r) 3 || Nat.ble 2 (R.filter (within · r)).length
def test₂ (R : List (List Bool)) : Bool := R.all fun r => !Nat.beq (many r) 2 || Nat.ble (R.filter (within · r)).length 1
def test₃ (R : List (List Bool)) : Bool := R.all fun r => !Nat.beq (many r) 2 || (!R.all (within r ·) ||
  (!Nat.ble 2 (R.filter fun s => Nat.ble 3 (many s)).length || R.all fun s => Nat.ble (many s) 3))

def tests (R : List (List Bool)) : Bool := test₁ R && (test₂ R && test₃ R)

/-- **The tests on the pattern say what `Short` says.** -/
theorem tests_iff (hy : ys.Nodup) (clean : ∀ a ∈ ss, a.Nodup ∧ ∀ x ∈ a, x ∈ ys) : tests (ss.map (row ys)) = true ↔ Short ss := by
  have n {a : List α} (ha : a ∈ ss) : many (row ys a) = a.length := many_row hy (clean a ha).1 (clean a ha).2
  have k (a : List α) : ((ss.map (row ys)).filter (within · (row ys a))).length = (keep a ss).length := by
    rw [List.filter_map, List.length_map]
    refine congrArg List.length (List.filter_congr fun b hb => ?_)
    rw [Bool.eq_iff_iff]
    exact (within_row ys (clean b hb).2).trans
      (List.all_eq_true.trans (forall_congr' fun _ => forall_congr' fun _ => decide_eq_true_iff)).symm
  have big : ((ss.map (row ys)).filter fun s => Nat.ble 3 (many s)).length = (ss.filter fun b => Nat.ble 3 b.length).length := by
    rw [List.filter_map, List.length_map]
    exact congrArg List.length (List.filter_congr fun b hb => congrArg (Nat.ble 3) (n hb))
  have imp {b c : Bool} {p q : Prop} (hb : b = true ↔ p) (hc : c = true ↔ q) : (!b || c) = true ↔ (p → q) := by
    cases b with
    | true => exact ⟨fun h _ => hc.mp h, fun h => hc.mpr (h (hb.mp rfl))⟩
    | false => exact ⟨fun _ h => (Bool.noConfusion (hb.mpr h)), fun _ => rfl⟩
  have beq (i j : Nat) : Nat.beq i j = true ↔ i = j := ⟨Nat.eq_of_beq_eq_true, fun e => e ▸ Nat.beq_refl i⟩
  have t₁ : test₁ (ss.map (row ys)) = true ↔ ∀ a ∈ ss, a.length = 3 → 2 ≤ (keep a ss).length := by
    unfold test₁
    rw [List.all_map, List.all_eq_true]
    refine forall_congr' fun a => forall_congr' fun ha => imp ((beq ..).trans (by rw [n ha])) ?_
    rw [k]; exact (iff_of_eq Nat.ble_eq)
  have t₂ : test₂ (ss.map (row ys)) = true ↔ ∀ a ∈ ss, a.length = 2 → (keep a ss).length ≤ 1 := by
    unfold test₂
    rw [List.all_map, List.all_eq_true]
    refine forall_congr' fun a => forall_congr' fun ha => imp ((beq ..).trans (by rw [n ha])) ?_
    rw [k]; exact (iff_of_eq Nat.ble_eq)
  have t₃ : test₃ (ss.map (row ys)) = true ↔ ∀ a ∈ ss, a.length = 2 → (∀ b ∈ ss, ∀ x ∈ a, x ∈ b) →
      2 ≤ (ss.filter fun b => Nat.ble 3 b.length).length → ∀ c ∈ ss, c.length ≤ 3 := by
    unfold test₃
    rw [List.all_map, List.all_eq_true, big]
    refine forall_congr' fun a => forall_congr' fun ha => imp ((beq ..).trans (by rw [n ha])) (imp ?_ (imp (iff_of_eq Nat.ble_eq) ?_))
    · rw [List.all_map, List.all_eq_true]
      exact forall_congr' fun b => forall_congr' fun _ => within_row ys (clean a ha).2
    · rw [List.all_map, List.all_eq_true]
      exact forall_congr' fun c => forall_congr' fun hc => by
        show Nat.ble (many (row ys c)) 3 = true ↔ _; rw [n hc]; exact (iff_of_eq Nat.ble_eq)
  unfold tests
  rw [Bool.and_eq_true_iff, Bool.and_eq_true_iff, t₁, t₂, t₃]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

/-- **The order of the lists doesn't matter** for the tests, nor do the names of the fields, since `Short` has none. -/
theorem Short.perm (S : Short ss) {tt : List (List α)} (e : ss.Perm tt) : Short tt where
  three a ha h := (e.filter _).length_eq ▸ S.three a (e.mem_iff.mpr ha) h
  two a ha h := (e.filter _).length_eq ▸ S.two a (e.mem_iff.mpr ha) h
  common a ha h o big c hc := S.common a (e.mem_iff.mpr ha) h (fun b hb => o b (e.mem_iff.mp hb)) ((e.filter _).length_eq.symm ▸ big) c
    (e.mem_iff.mpr hc)

end Cleap.Trace.Obs.FieldsEnv.Rest.Lists
