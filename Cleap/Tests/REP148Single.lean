import Cleap.Bridge.REP118Faces
import Cleap.Tests.REP141Places
import Cleap.Tests.REP148Charge

/-!
# Cleap.Tests.REP148Single: a face with only one of the three extra lists (step REP148)

doc/TASK-LEAN-AFTER-1314.md; results in doc/reports/REPORT-REP148.md. The three extra lists are those of `REP148Charge`. Leave out
the field `0`, or the field `6`. The lists without this field are the extra lists of the six other fields.

* `Early.order`: the pairs of the template run along `0 1 2 3 4 5 6`. So the order of step REP141 is this one, and
  **`rank_eq`**: the place of a field is its number, or one less if it comes after the field that is left out.
* **`Early.some`**: at least one list is left. Otherwise five faces would be tight, and step REP94 allows four.
* **`Early.alone`**: if just one is left, its places are one of the 38 lists of step REP141.
* `points`: 0 for a list with the field, 1 for one without it, and 2 if its places are among the 38. **`Early.points`**: both
  conditions together say that the three lists have 2 points or more.
* **`Early.candidate`**: all that is known, as a check. **`Late.candidate`**: the same for the template `late`, read backwards.
-/

namespace Cleap.Tests.REP148

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest
open Cleap.Trace.Obs.FieldsEnv.Absent (Word Kind Upto pos)
open Cleap.Tests.REP94 (early late words)
open Cleap.Tests.REP141 (places)

/-- The place of a field without the field `x`. -/
def rank (x y : Nat) : Nat := bif Nat.blt x y then y - 1 else y

/-- **Ranks are places.** -/
theorem rank_eq : ∀ x ∈ Upto 6, ∀ y ∈ without x (Upto 6), pos y (without x (Upto 6)) = rank x y := by decide +kernel

/-- What a list without `x` counts for the face without `x`. -/
def points (x : Nat) (v : Word) : Nat :=
  bif v.any (Nat.beq x) then 0 else bif places.any (Absent.same (v.map (rank x))) then 2 else 1

/-- **What is known about three lists.** -/
def candidate (p q r : Word) : Bool := decide (4242 ≤ charge p + charge q + charge r) &&
  [0, 6].all fun x => Nat.ble 2 (points x p + points x q + points x r)

theorem points_with {x : Nat} {v : Word} (h : x ∈ v) : points x v = 0 := by
  unfold points
  rw [List.any_eq_true.mpr ⟨x, h, Nat.beq_refl x⟩]; rfl

theorem points_without {x : Nat} {v : Word} (h : x ∉ v) : 1 ≤ points x v := by
  unfold points
  cases e : v.any (Nat.beq x) with
  | true =>
    obtain ⟨y, hy, e⟩ := List.any_eq_true.mp e
    exact (h (Nat.eq_of_beq_eq_true e ▸ hy)).elim
  | false => show 1 ≤ (bif _ then 2 else 1 : Nat); cases places.any _ <;> decide

theorem points_place {x : Nat} {v : Word} (h : x ∉ v) (hp : v.map (rank x) ∈ places) : points x v = 2 := by
  unfold points
  cases e : v.any (Nat.beq x) with
  | true =>
    obtain ⟨y, hy, e⟩ := List.any_eq_true.mp e
    exact (h (Nat.eq_of_beq_eq_true e ▸ hy)).elim
  | false => rw [List.any_eq_true.mpr ⟨_, hp, Absent.same_iff.mpr rfl⟩]; rfl

/-- The template has all pairs along the numbers. -/
theorem template_runs : ∀ x ∈ Upto 6, ∀ y ∈ Upto 6, x < y → [x, y] ∈ words [] early := by decide +kernel

namespace Early

variable {ws : List Word} {p q r : Word} (h : Early ws p q r)
include h

theorem four_long {a : Word} (ha : a ∈ [p, q, r]) : 4 ≤ a.length :=
  length_le_of_nodup (by decide : four.Nodup) (h.common a ha)

/-- **All pairs run along the numbers**, and along no other listing. -/
theorem order {x : Nat} {ys : List Nat} (hp : ys.Perm (without x (Upto 6))) (R : Runs ws ys) : ys = without x (Upto 6) := by
  have L := h.table.surplus.line (Absent.range_nodup 7) h.table.empty fun a ha => ⟨(h.table.clean a ha).1, h.four_long ha⟩
  refine L.unique hp (fun y hy => (mem_without.mp (hp.mem_iff.mp hy)).1) R ?_
  have N : (Upto 6).Pairwise (· < ·) := by decide
  exact (N.imp_of_mem fun ha hb l => h.template _ (template_runs _ ha _ hb l)).sublist List.filter_sublist

/-- **At least one list is left** without another field. -/
theorem some {x : Nat} (hx : x ∈ Upto 6) (hn : x ∉ four) : ∃ a ∈ [p, q, r], x ∉ a := Decidable.byContradiction fun no => by
  have all : ∀ c ∈ x :: four, ∀ a ∈ [p, q, r], c ∈ a := fun c hc a ha => by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Decidable.byContradiction fun n => no ⟨a, ha, n⟩
    · exact h.common a ha c hc
  -- the names in the type of seven numbers, for step REP94
  let f : Nat → Fin 7 := fun x => ⟨x % 7, Nat.mod_lt _ (by decide)⟩
  have inj : ∀ x ∈ Upto 6, ∀ y ∈ Upto 6, f x = f y → x = y := by decide
  have S := h.table.surplus.map (Absent.range_nodup 7) (fun a ha => (h.table.clean a ha).2) inj
  have e : (Upto 6).map f = List.finRange 7 := by decide
  rw [e] at S
  have F : ∀ m ∈ (x :: four).map f, Tight (keep (without m (List.finRange 7)) (ws.map (List.map f))) (without m (List.finRange 7)) :=
    fun m hm => (face_tight S (List.nodup_finRange 7) (List.mem_map.mpr ⟨[], h.table.empty, rfl⟩)
      (fun _ _ y _ => List.mem_finRange y) ((by decide : ∀ m : Fin 7, 2 ≤ (without m (List.finRange 7)).length) m)).mpr
        fun a ha => by
          obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
          exact List.mem_map_of_mem (all c hc b hb)
  have sub : ∀ c ∈ x :: four, c ∈ Upto 6 := fun c hc => (List.mem_cons.mp hc).elim (· ▸ hx)
    ((by decide : ∀ c ∈ four, c ∈ Upto 6) c)
  have d : ((x :: four).map f).Nodup := nodup_names inj (List.nodup_cons.mpr ⟨hn, by decide⟩) sub
  exact absurd (show 5 ≤ 4 from REP94.four (List.nodup_finRange 7) (by decide) List.mem_finRange d F) (by decide)

/-- **If one list is left, its places are one of the 38.** -/
theorem alone {x : Nat} (hx : x ∈ Upto 6) {a : Word} (e : left x [p, q, r] = [a]) : a.map (rank x) ∈ places := by
  have ha := mem_left.mp (e ▸ List.mem_cons_self : a ∈ left x [p, q, r])
  obtain ⟨ys, hp, R, m⟩ := REP141.alone h.table (Absent.range_nodup 7) (by decide) hx e (h.four_long ha.1)
  rw [h.order hp R] at m
  have : (a.map fun y => pos y (without x (Upto 6))) = a.map (rank x) := List.map_congr_left fun y hy =>
    rank_eq x hx y (mem_without.mpr ⟨(h.table.clean a ha.1).2 y hy, fun e => ha.2 (e ▸ hy)⟩)
  exact this ▸ m

/-- **Two points for each of the two faces.** -/
theorem points {x : Nat} (hx : x ∈ Upto 6) (hn : x ∉ four) : 2 ≤ points x p + points x q + points x r := by
  have one {a : Word} (e : left x [p, q, r] = [a]) (n : x ∉ a) : REP148.points x a = 2 := points_place n (h.alone hx e)
  have none : ¬ (x ∈ p ∧ x ∈ q ∧ x ∈ r) := fun ⟨a, b, c⟩ => by
    obtain ⟨l, hl, n⟩ := h.some hx hn
    rcases List.mem_cons.mp hl with rfl | hl
    · exact n a
    rcases List.mem_cons.mp hl with rfl | hl
    · exact n b
    · exact n (List.mem_singleton.mp hl ▸ c)
  have nil : left x ([] : List Word) = [] := rfl
  by_cases a : x ∈ p <;> by_cases b : x ∈ q <;> by_cases c : x ∈ r
  · exact (none ⟨a, b, c⟩).elim
  · have := one (by rw [left_cons_not a, left_cons_not b, left_cons_of c, nil]) c; omega
  · have := one (by rw [left_cons_not a, left_cons_of b, left_cons_not c, nil]) b; omega
  · have := points_without b; have := points_without c; omega
  · have := one (by rw [left_cons_of a, left_cons_not b, left_cons_not c, nil]) a; omega
  · have := points_without a; have := points_without c; omega
  · have := points_without a; have := points_without b; omega
  · have := points_without a; have := points_without b; omega

/-- **All three conditions.** -/
theorem candidate : candidate p q r = true := by
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.sum, List.all_eq_true.mpr fun x hx => Nat.ble_eq_true_of_le ?_⟩
  obtain ⟨h₁, h₂⟩ := (by decide : ∀ x ∈ [0, 6], x ∈ Upto 6 ∧ x ∉ four) x hx
  exact h.points h₁ h₂

end Early

/-! ## The other template -/

/-- **The same with the template `late`**: all lists have `2`, `3`, `4` and `5`, and none has `1`. -/
structure Late (ws : List Word) (p q r : Word) : Prop where
  table : Absent₃ ws (Upto 6) p q r
  template : ∀ v ∈ words [] late, v ∈ ws
  common : ∀ a ∈ [p, q, r], ∀ c ∈ [2, 3, 4, 5], c ∈ a
  free : ∀ a ∈ [p, q, r], 1 ∉ a

/-- A table read backwards. -/
theorem surplus_back {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs : List α} (S : Surplus ws xs rs) (hn : xs.Nodup) :
    Surplus (ws.map List.reverse) xs (rs.map List.reverse) where
  nodup _ h := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    exact Bij.nodup_back.mpr (S.nodup v hv)
  over _ h x hx := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    exact S.over v hv x (List.mem_reverse.mp hx)
  all m hm := by
    have move (l : List (List α)) : (l.map List.reverse).map (without m) = (l.map (without m)).map List.reverse := by
      rw [List.map_map, List.map_map]
      exact List.map_congr_left fun v _ => Bij.without_reverse
    rw [move, move]
    refine ((S.all m hm).map _).trans ?_
    rw [List.map_append]
    refine .append_left _ (Extra.same_perm (Extra.targets_nodup hn m) ?_ fun u => ?_)
    · exact List.pairwise_map.mpr ((Extra.targets_nodup hn m).imp fun ne e => ne (List.reverse_inj.mp e))
    · rw [Extra.mem_targets, List.mem_map]
      constructor
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨h₁, h₂⟩ := Extra.mem_targets.mp hv
        exact ⟨Bij.nodup_back.mpr h₁, fun x hx => h₂ x (List.mem_reverse.mp hx)⟩
      · exact fun ⟨h₁, h₂⟩ => ⟨u.reverse, Extra.mem_targets.mpr ⟨Bij.nodup_back.mpr h₁, fun x hx =>
          h₂ x (List.mem_reverse.mp hx)⟩, List.reverse_reverse u⟩

theorem mem_flip {w : Word} {x : Nat} (hw : ∀ y ∈ w, y ∈ Upto 6) (hx : x ∈ Upto 6) : x ∈ REP94.flip w ↔ 6 - x ∈ w := by
  unfold REP94.flip
  rw [List.mem_reverse, List.mem_map]
  have up {y : Nat} (h : y ∈ Upto 6) : y ≤ 6 := Absent.upto.mp h
  have := up hx
  exact ⟨fun ⟨y, hy, e⟩ => by
    have := up (hw y hy)
    exact (show 6 - x = y from e ▸ Nat.sub_sub_self this) ▸ hy, fun h => ⟨6 - x, h, Nat.sub_sub_self this⟩⟩

theorem flip_flip {w : Word} (hw : ∀ y ∈ w, y ∈ Upto 6) : REP94.flip (REP94.flip w) = w := by
  unfold REP94.flip
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  exact (List.map_congr_left fun x hx => by
    have : x ≤ 6 := Absent.upto.mp (hw x hx)
    show 6 - (6 - x) = x
    omega).trans (List.map_id w)

/-- **Read backwards, with the fields in the opposite order, it is the first situation.** -/
theorem Late.flip {ws : List Word} {p q r : Word} (h : Late ws p q r) :
    Early (ws.map REP94.flip) (REP94.flip p) (REP94.flip q) (REP94.flip r) := by
  have T := h.table
  have inj : ∀ x ∈ Upto 6, ∀ y ∈ Upto 6, 6 - x = 6 - y → x = y := by decide
  have e (l : List Word) : (l.map (List.map (6 - ·))).map List.reverse = l.map REP94.flip := List.map_map ..
  have up : ∀ a ∈ [p, q, r], ∀ x ∈ a, x ∈ Upto 6 := fun a ha => (T.clean a ha).2
  have S₀ := T.surplus.map (Absent.range_nodup 7) up inj
  have S₁ := surplus_back S₀ (nodup_names inj (Absent.range_nodup 7) fun _ h => h)
  rw [e, e] at S₁
  have S : Surplus (ws.map REP94.flip) (Upto 6) [REP94.flip p, REP94.flip q, REP94.flip r] := by
    have m : ∀ x, x ∈ (Upto 6).map (6 - ·) ↔ x ∈ Upto 6 := fun x => by
      rw [show (Upto 6).map (6 - ·) = (Upto 6).reverse by decide, List.mem_reverse]
    refine ⟨S₁.nodup, fun w hw x hx => (m x).mp (S₁.over w hw x hx), fun c hc => ?_⟩
    refine (S₁.all c ((m c).mpr hc)).trans (.append_left _ (Extra.same_perm
      (Extra.targets_nodup (Absent.range_nodup 7) c)
      (Extra.targets_nodup (nodup_names inj (Absent.range_nodup 7) fun _ h => h) c) fun u => ?_))
    rw [Extra.mem_targets, Extra.mem_targets]
    exact and_congr Iff.rfl (forall_congr' fun x => imp_congr Iff.rfl (and_congr (m x) Iff.rfl))
  have list {a : Word} (ha : a ∈ [REP94.flip p, REP94.flip q, REP94.flip r]) : ∃ b ∈ [p, q, r], REP94.flip b = a :=
    List.mem_map.mp (show a ∈ [p, q, r].map REP94.flip from ha)
  have over : ∀ w ∈ ws, ∀ x ∈ w, x ∈ Upto 6 := T.surplus.over
  refine ⟨⟨S, List.mem_map.mpr ⟨[], T.empty, rfl⟩, ?_, fun a ha => ?_, fun a ha hw => ?_⟩, fun v hv => ?_, fun a ha c hc => ?_,
    fun a ha h₅ => ?_⟩
  · exact List.pairwise_map.mpr (T.distinct.imp_of_mem fun ha hb ne e => ne (by
      rw [← flip_flip (over _ ha), e, flip_flip (over _ hb)]))
  · obtain ⟨b, hb, rfl⟩ := list ha
    refine ⟨Bij.nodup_back.mpr (nodup_names inj (T.clean b hb).1 (up b hb)), fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    exact Absent.upto.mpr (Nat.sub_le 6 y)
  · obtain ⟨b, hb, rfl⟩ := list ha
    obtain ⟨w, hw, e⟩ := List.mem_map.mp hw
    refine T.absent b hb ?_
    rw [← flip_flip (up b hb), ← e, flip_flip (over w hw)]
    exact hw
  · have o : ∀ x ∈ v, x ∈ Upto 6 := fun x hx => Absent.upto.mpr (Nat.le_of_ble_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp (REP112.templates early (.head _)).2 v hv) x hx))
    exact List.mem_map.mpr ⟨REP94.flip v, h.template _ (REP94.mirror.1 v hv), flip_flip o⟩
  · obtain ⟨b, hb, rfl⟩ := list ha
    obtain ⟨h₁, h₂⟩ := (by decide : ∀ c ∈ four, c ∈ Upto 6 ∧ 6 - c ∈ [2, 3, 4, 5]) c hc
    exact (mem_flip (up b hb) h₁).mpr (h.common b hb _ h₂)
  · obtain ⟨b, hb, rfl⟩ := list ha
    exact h.free b hb ((mem_flip (up b hb) (by decide)).mp h₅)

/-- **All three conditions for `late`.** -/
theorem Late.candidate {ws : List Word} {p q r : Word} (h : Late ws p q r) :
    candidate (REP94.flip p) (REP94.flip q) (REP94.flip r) = true := h.flip.candidate

end Cleap.Tests.REP148
