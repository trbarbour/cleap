import Cleap.Bridge.REP121Order
import Cleap.Bridge.REP141Faces

/-!
# Cleap.Bridge.REP152Faces: seven fields named along their pairs, and the faces (step REP152)

doc/TASK-LEAN-AFTER-1314.md. Three absent lists of four fields or more leave a linear order of the fields (step REP118).

* `Seven`: the fields are `0` to `6` in this order. **`seven_of`**: each table with three such lists has this form.
* `face a`: the table without the field `a`, whose other fields get the names `0` to `5`. `mem_face`: its words. `face_surplus`: its
  absent lists are those without `a`. `face_runs`, `face_ranked`: it is in the form of step REP62 or of step REP121.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Seven

open Rest
open Absent (Word pos)

/-- The name of a field without `a`. The field `a` itself gets the last one. -/
def lower (a x : Nat) : Nat := if x = a then 6 else if a < x then (if x ≤ 6 then x - 1 else x) else x

/-- The field with this name without `a`. -/
def raise (a x : Nat) : Nat := if x < a then x else x + 1

/-- The three cases of a name. -/
theorem lower_eq {a : Nat} (x : Nat) : x = a ∧ lower a x = 6 ∨ x < a ∧ lower a x = x ∨ a < x ∧ x ≤ 6 ∧ lower a x + 1 = x ∨
    a < x ∧ 6 < x ∧ lower a x = x := by
  unfold lower
  by_cases h₁ : x = a
  · exact .inl ⟨h₁, ite_eq_left h₁⟩
  rw [ite_eq_right h₁]
  by_cases h₂ : a < x
  · rw [ite_eq_left h₂]
    by_cases h₃ : x ≤ 6
    · rw [ite_eq_left h₃]; exact .inr (.inr (.inl ⟨h₂, h₃, by omega⟩))
    · rw [ite_eq_right h₃]; exact .inr (.inr (.inr ⟨h₂, Nat.lt_of_not_le h₃, rfl⟩))
  · rw [ite_eq_right h₂]; exact .inr (.inl ⟨by omega, rfl⟩)

theorem lower_inj {a : Nat} (ha : a < 7) (x y : Nat) (e : lower a x = lower a y) : x = y := by
  rcases lower_eq (a := a) x with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ <;>
    rcases lower_eq (a := a) y with ⟨_, h'⟩ | ⟨_, h'⟩ | ⟨_, _, h'⟩ | ⟨_, _, h'⟩ <;> omega

theorem lower_raise : ∀ a < 7, ∀ x < 6, lower a (raise a x) = x ∧ raise a x < 7 ∧ raise a x ≠ a := by decide
theorem raise_lower : ∀ a < 7, ∀ x < 7, x ≠ a → raise a (lower a x) = x := by decide
theorem raise_lt : ∀ a < 7, ∀ x < 6, ∀ y < 6, x < y → raise a x < raise a y := by decide
theorem lowered : ∀ a < 7, (without a (List.range 7)).map (lower a) = List.range 6 := by decide

/-- Without two fields: it doesn't matter which one goes first. -/
theorem raise_raise : ∀ a < 7, ∀ c < a, ∀ x < 5, raise a (raise c x) = raise c (raise (a - 1) x) := by decide

/-- **Three absent lists of four fields or more, and the fields are named along the pairs.** -/
structure Named (ws : List Word) (p q r : Word) : Prop where
  table : Absent₃ ws (List.range 7) p q r
  pairs : ∀ a b, a < b → b < 7 → [a, b] ∈ ws
  long : ∀ s ∈ [p, q, r], 4 ≤ s.length

/-- **Each table with three such lists has this form.** `f` gives the names. -/
theorem seven_of {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q r : List α} (h : Absent₃ ws xs p q r) (hx : xs.Nodup)
    (h₇ : xs.length = 7) (h₄ : ∀ s ∈ [p, q, r], 4 ≤ s.length) :
    ∃ f : α → Nat, (∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) ∧ (∀ x ∈ xs, f x < 7) ∧ (∀ n < 7, ∃ x ∈ xs, f x = n) ∧
      Named (ws.map (List.map f)) (p.map f) (q.map f) (r.map f) := by
  have long : ∀ s ∈ [p, q, r], s.Nodup ∧ 4 ≤ s.length := fun s hs => ⟨(h.clean s hs).1, h₄ s hs⟩
  have L := h.surplus.line hx h.empty long
  have P := arrange_perm ws xs
  have R := L.runs hx fun _ h => h
  generalize arrange ws xs = ys at P R
  have hy := P.nodup_iff.mpr hx
  have hf : ∀ x ∈ xs, ∀ y ∈ xs, pos x ys = pos y ys → x = y := fun x hx y hy =>
    Absent.pos_inj (P.mem_iff.mpr hx) (P.mem_iff.mpr hy)
  have e : ys.map (fun x => pos x ys) = List.range 7 := by
    have h := Absent.pos_list (s := 0) hy
    rw [P.length_eq, h₇] at h
    exact (List.map_congr_left fun _ _ => (Nat.zero_add _).symm).trans (h.trans List.range_eq_range'.symm)
  have len : ys.length = 7 := P.length_eq.trans h₇
  have m {x : Nat} : x ∈ xs.map (fun x => pos x ys) ↔ x ∈ List.range 7 := by rw [← e, (P.map _).mem_iff]
  have at_ {i : Nat} (hi : i < ys.length) : pos ys[i] ys = i := by
    have := congrArg (·[i]?) e
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, List.getElem?_range (len ▸ hi : i < 7)] at this
    exact Option.some.inj this
  have S := h.surplus.map hx (fun a ha => (h.clean a ha).2) hf
  have low {x : α} (hx : x ∈ xs) : pos x ys < 7 := List.mem_range.mp (m.mp (List.mem_map.mpr ⟨x, hx, rfl⟩))
  refine ⟨fun x => pos x ys, hf, fun x hx => low hx, fun n hn => ?_, ⟨⟨⟨S.nodup, fun w hw x hx => m.mp (S.over w hw x hx),
    fun a ha => (S.all a (m.mpr ha)).trans (.append_left _ (Extra.same_perm (Extra.targets_nodup ((Reuse.nodup_range _)) a)
      (Extra.targets_nodup (nodup_map hx hf) a) fun u => ?_))⟩, List.mem_map.mpr ⟨[], h.empty, rfl⟩,
    List.pairwise_map.mpr (h.distinct.imp_of_mem fun ha hb ne e => ne (Rest.names_inj hf (h.surplus.over _ ha) (h.surplus.over _ hb) e)),
    fun a ha => ?_, fun a ha => ?_⟩, fun a b hab hb => ?_, fun s hs => ?_⟩⟩
  · obtain ⟨x, hx, e⟩ := List.mem_map.mp (m.mpr (List.mem_range.mpr hn))
    exact ⟨x, hx, e⟩
  · rw [Extra.mem_targets, Extra.mem_targets]
    exact and_congr Iff.rfl (forall_congr' fun x => imp_congr Iff.rfl (and_congr m Iff.rfl))
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (show a ∈ [p, q, r].map (List.map fun x => pos x ys) from ha)
    obtain ⟨n, o⟩ := h.clean b hb
    refine ⟨nodup_map n fun x hx y hy => hf x (o x hx) y (o y hy), fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (low (o y hy))
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (show a ∈ [p, q, r].map (List.map fun x => pos x ys) from ha)
    intro hw
    obtain ⟨v, hv, e⟩ := List.mem_map.mp hw
    exact h.absent b hb (Rest.names_inj hf (h.surplus.over _ hv) (h.clean b hb).2 e ▸ hv)
  · exact List.mem_map.mpr ⟨_, List.pairwise_iff_getElem.mp R a b (by omega) (by omega) hab,
      by rw [List.map_cons, List.map_cons, at_, at_]; rfl⟩
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (show s ∈ [p, q, r].map (List.map fun x => pos x ys) from hs)
    rw [List.length_map]; exact h₄ b hb

/-! ## The faces -/

/-- The table without the field `a`. -/
def face (a : Nat) (ws : List Word) : List Word := (keep (without a (List.range 7)) ws).map (List.map (lower a))

/-- The words over the names `0` to `5`. -/
theorem mem_face {ws : List Word} {a : Nat} (ha : a < 7) {w : Word}
    (h : ∀ x ∈ w, x < 6) : w ∈ face a ws ↔ w.map (raise a) ∈ ws := by
  have back : (w.map (raise a)).map (lower a) = w := by
    rw [List.map_map]
    exact (List.map_congr_left fun x hx => (lower_raise a ha x (h x hx)).1).trans (List.map_id' w)
  constructor
  · intro m
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp m
    obtain ⟨hv, o⟩ := mem_keep.mp hv
    have : (v.map (lower a)).map (raise a) = v := by
      rw [List.map_map]
      refine (List.map_congr_left fun x hx => ?_).trans (List.map_id' v)
      obtain ⟨h₁, h₂⟩ := mem_without.mp (o x hx)
      exact raise_lower a ha x (List.mem_range.mp h₁) h₂
    exact this.symm ▸ hv
  · intro m
    refine List.mem_map.mpr ⟨_, mem_keep.mpr ⟨m, fun x hx => ?_⟩, back⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, h₁, h₂⟩ := lower_raise a ha y (h y hy)
    exact mem_without.mpr ⟨List.mem_range.mpr h₁, h₂⟩

section
variable {ws : List Word} {p q r : Word} (h : Named ws p q r) {a : Nat} (ha : a < 7)
include h ha

theorem face_surplus : Rest.Surplus (face a ws) (List.range 6) ((left a [p, q, r]).map (List.map (lower a))) ∧ [] ∈ face a ws := by
  have S := (h.table.surplus.face (Reuse.nodup_range _) (fun b hb => (h.table.clean b hb).2) a).map
    ((Reuse.nodup_range _).sublist List.filter_sublist) (f := lower a) (fun b hb x hx => ?_) fun x _ y _ => lower_inj ha x y
  · rw [lowered a ha] at S
    exact ⟨S, List.mem_map.mpr ⟨[], mem_keep.mpr ⟨h.table.empty, nofun⟩, rfl⟩⟩
  · obtain ⟨hb, na⟩ := mem_left.mp hb
    exact mem_without.mpr ⟨(h.table.clean b hb).2 x hx, fun e => na (e ▸ hx)⟩

theorem face_lacks : Lacks (face a ws) ((left a [p, q, r]).map (List.map (lower a))) (List.range 6) :=
  ((h.table.at_ (Reuse.nodup_range _) a).map (lower_inj ha)).congr fun x => by rw [lowered a ha]

theorem face_pair {x y : Nat} (hxy : x < y) (hy : y < 6) : [x, y] ∈ face a ws :=
  (mem_face ha (List.forall_mem_cons.mpr ⟨Nat.lt_trans hxy hy, List.forall_mem_cons.mpr ⟨hy, List.forall_mem_nil _⟩⟩)).mpr
    (h.pairs _ _ (raise_lt a ha x (Nat.lt_trans hxy hy) y hy hxy) (lower_raise a ha y hy).2.1)

/-- **Without a field that all three lists have**, the table is tight. -/
theorem face_tight (e : left a [p, q, r] = []) : Tight (face a ws) (List.range 6) ∧ Runs (face a ws) (List.range 6) := by
  have S := face_surplus h ha
  rw [e] at S
  refine ⟨(tight_iff_none (Reuse.nodup_range _) (by decide)).mpr S, List.pairwise_iff_getElem.mpr fun i j hi hj hij => ?_⟩
  rw [List.getElem_range, List.getElem_range]
  exact face_pair h ha hij (by rwa [List.length_range] at hj)

/-- **Without a field that two of them have**, one list is absent. -/
theorem face_ranked {s : Word} (e : left a [p, q, r] = [s]) : Single.Ranked (face a ws) (s.map (lower a)) := by
  have L := face_lacks h ha
  rw [e] at L
  refine ⟨L, fun v hv => ?_⟩
  rcases Single.of_sure hv with rfl | ⟨x, y, h₁, h₂, rfl⟩ | ⟨x, y, z, h₁, h₂, h₃, rfl⟩
  · exact L.empty
  · exact face_pair h ha h₁ h₂
  · have hy := Nat.lt_trans h₂ h₃
    have hx := Nat.lt_trans h₁ hy
    have t := h.table.surplus.line_three (Reuse.nodup_range _) h.table.empty (fun b hb => ⟨(h.table.clean b hb).1, h.long b hb⟩)
      (h.pairs _ _ (raise_lt a ha x hx y hy h₁) (lower_raise a ha y hy).2.1)
      (h.pairs _ _ (raise_lt a ha y hy z h₃ h₂) (lower_raise a ha z h₃).2.1)
    exact (mem_face ha (List.forall_mem_cons.mpr ⟨h₃, List.forall_mem_cons.mpr ⟨hy,
      List.forall_mem_cons.mpr ⟨hx, List.forall_mem_nil _⟩⟩⟩)).mpr t

end

end Cleap.Trace.Obs.FieldsEnv.Seven
