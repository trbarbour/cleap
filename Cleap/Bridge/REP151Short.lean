import Cleap.Bridge.REP152Faces

/-!
# Cleap.Bridge.REP151Short: seven fields with an absent list of three (step REP151)

doc/TASK-LEAN-AFTER-1314.md. One of three absent lists has three fields, which the two others have too. The pairs of these three fields
can go round in a circle, so all seven fields needn't have a linear order. But the four others have one.

* `Short`: the names of the fields. The short list is `0, 1, 2`, and `3` to `6` are named along their pairs. **`short_of`**: each table
  with such lists has this form.
* `lacks_face`: a face of a table lacks the lists without its field. `whole_face`: without the field 0, 1 or 2 it lacks no list.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Seven

open Rest
open Absent (Word pos)

/-- **The names of the fields along a listing.** -/
theorem listed {α : Type} [DecidableEq α] {ws : List (List α)} {xs ys p q r : List α} (h : Absent₃ ws xs p q r) (hx : xs.Nodup)
    (h₇ : xs.length = 7) (P : ys.Perm xs) :
    (∀ x ∈ xs, ∀ y ∈ xs, pos x ys = pos y ys → x = y) ∧ (∀ i (hi : i < ys.length), pos ys[i] ys = i) ∧
      Absent₃ (ws.map (List.map fun x => pos x ys)) (List.range 7) (p.map fun x => pos x ys) (q.map fun x => pos x ys)
        (r.map fun x => pos x ys) := by
  have hy := P.nodup_iff.mpr hx
  have hf : ∀ x ∈ xs, ∀ y ∈ xs, pos x ys = pos y ys → x = y := fun x hx y hy =>
    Absent.pos_inj (P.mem_iff.mpr hx) (P.mem_iff.mpr hy)
  have e : ys.map (fun x => pos x ys) = List.range 7 := by
    have h := Absent.pos_list (s := 0) hy
    rw [P.length_eq, h₇] at h
    exact (List.map_congr_left fun _ _ => (Nat.zero_add _).symm).trans (h.trans List.range_eq_range'.symm)
  have len : ys.length = 7 := P.length_eq.trans h₇
  have m {x : Nat} : x ∈ xs.map (fun x => pos x ys) ↔ x ∈ List.range 7 := by rw [← e, (P.map _).mem_iff]
  have S := h.surplus.map hx (fun a ha => (h.clean a ha).2) hf
  refine ⟨hf, fun i hi => ?_, ⟨⟨S.nodup, fun w hw x hx => m.mp (S.over w hw x hx),
    fun a ha => (S.all a (m.mpr ha)).trans (.append_left _ (Extra.same_perm (Extra.targets_nodup ((Reuse.nodup_range _)) a)
      (Extra.targets_nodup (nodup_map hx hf) a) fun u => ?_))⟩, List.mem_map.mpr ⟨[], h.empty, rfl⟩,
    List.pairwise_map.mpr (h.distinct.imp_of_mem fun ha hb ne e => ne (Rest.names_inj hf (h.surplus.over _ ha) (h.surplus.over _ hb) e)),
    fun a ha => ?_, fun a ha => ?_⟩⟩
  · have := congrArg (·[i]?) e
    simp only [List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some, List.getElem?_range (len ▸ hi : i < 7)] at this
    exact Option.some.inj this
  · rw [Extra.mem_targets, Extra.mem_targets]
    exact and_congr Iff.rfl (forall_congr' fun x => imp_congr Iff.rfl (and_congr m Iff.rfl))
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (show a ∈ [p, q, r].map (List.map fun x => pos x ys) from ha)
    obtain ⟨n, o⟩ := h.clean b hb
    refine ⟨nodup_map n fun x hx y hy => hf x (o x hx) y (o y hy), fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact m.mp (List.mem_map.mpr ⟨y, o y hy, rfl⟩)
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (show a ∈ [p, q, r].map (List.map fun x => pos x ys) from ha)
    intro hw
    obtain ⟨v, hv, e⟩ := List.mem_map.mp hw
    exact h.absent b hb (Rest.names_inj hf (h.surplus.over _ hv) (h.clean b hb).2 e ▸ hv)

/-- **The short list is `0, 1, 2`, and the other fields are named along their pairs.** -/
structure Short (ws : List Word) (q r : Word) : Prop where
  table : Absent₃ ws (List.range 7) [0, 1, 2] q r
  common : ∀ x < 3, x ∈ q ∧ x ∈ r
  pairs : ∀ a b, 3 ≤ a → a < b → b < 7 → [a, b] ∈ ws

/-- **Each table with such lists has this form.** `f` gives the names. -/
theorem short_of {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q r : List α} (h : Absent₃ ws xs p q r) (hx : xs.Nodup)
    (h₇ : xs.length = 7) (h₃ : p.length = 3) (common : ∀ x ∈ p, x ∈ q ∧ x ∈ r) :
    ∃ f : α → Nat, (∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) ∧ p.map f = [0, 1, 2] ∧
      Short (ws.map (List.map f)) (q.map f) (r.map f) := by
  obtain ⟨hp, op⟩ := h.clean p (.head _)
  let ds := xs.filter fun x => !decide (x ∈ p)
  have md {x : α} : x ∈ ds ↔ x ∈ xs ∧ x ∉ p := by
    show x ∈ xs.filter _ ↔ _
    rw [List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not]
  have hd : ds.Nodup := hx.sublist List.filter_sublist
  -- The four other fields have a linear order: a face without a field of the short list lacks no list.
  have R : Runs ws (arrange ws ds) := by
    match p, h₃ with
    | a :: p', _ =>
      have ma : a ∈ a :: p' := .head _
      have F := h.surplus.face hx (fun b hb => (h.clean b hb).2) a
      have e : left a [a :: p', q, r] = [] := by
        rw [left_cons_not ma, left_cons_not (common a ma).1, left_cons_not (common a ma).2]; rfl
      rw [e] at F
      have L := F.line (hx.sublist List.filter_sublist) (mem_keep.mpr ⟨h.empty, nofun⟩) nofun
      have sub {x : α} (hx : x ∈ ds) : x ∈ without a xs :=
        mem_without.mpr ⟨(md.mp hx).1, fun e => (md.mp hx).2 (e ▸ ma)⟩
      refine Line.runs (xs := ds) ⟨fun x hx y hy ne => ?_, fun x hx y hy z hz h₁ h₂ => ?_⟩ hd fun _ h => h
      · have := L.one x (sub hx) y (sub hy) ne
        rwa [two_mem (sub hx) (sub hy), two_mem (sub hy) (sub hx)] at this
      · exact (two_mem (sub hx) (sub hz)).mp (L.trans x (sub hx) y (sub hy) z (sub hz) ((two_mem (sub hx) (sub hy)).mpr h₁)
          ((two_mem (sub hy) (sub hz)).mpr h₂))
  have Q := arrange_perm ws ds
  generalize arrange ws ds = es at R Q
  have P : (p ++ es).Perm xs := Extra.same_perm hx (List.nodup_append.mpr ⟨hp, Q.nodup_iff.mpr hd, fun x hx y hy e =>
    (md.mp (Q.mem_iff.mp hy)).2 (e ▸ hx)⟩) fun x => by
      rw [List.mem_append, Q.mem_iff, md]
      exact ⟨fun h => h.elim (op x) And.left, fun h => (Decidable.em (x ∈ p)).imp_right fun n => ⟨h, n⟩⟩
  obtain ⟨hf, at_, T⟩ := listed h hx h₇ P
  have len : (p ++ es).length = 7 := P.length_eq.trans h₇
  have e₃ : p.map (fun x => pos x (p ++ es)) = [0, 1, 2] := by
    match p, h₃ with
    | [a, b, c], _ =>
      have h₀ := at_ 0 (by omega)
      have h₁ := at_ 1 (by omega)
      have h₂ := at_ 2 (by omega)
      show [_, _, _] = _
      exact congr (congrArg _ h₀) (congr (congrArg _ h₁) (congrArg (· :: []) h₂))
  rw [e₃] at T
  refine ⟨fun x => pos x (p ++ es), hf, e₃, T, fun x hx => ?_, fun a b ha hab hb => ?_⟩
  · have : x ∈ p.map fun x => pos x (p ++ es) := by
      rw [e₃]; exact (by decide : ∀ x < 3, x ∈ [0, 1, 2]) x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp this
    exact ⟨List.mem_map_of_mem (common y hy).1, List.mem_map_of_mem (common y hy).2⟩
  · rw [List.length_append] at len
    have la : a - p.length < es.length := by omega
    have lb : b - p.length < es.length := by omega
    have at' {i : Nat} (hi : 3 ≤ i) (l : i - p.length < es.length) : pos es[i - p.length] (p ++ es) = i := by
      have := at_ i (by rw [List.length_append]; omega)
      rwa [List.getElem_append_right (by omega)] at this
    exact List.mem_map.mpr ⟨_, List.pairwise_iff_getElem.mp R _ _ la lb (by omega),
      by rw [List.map_cons, List.map_cons, at' ha la, at' (by omega) lb]; rfl⟩

section
variable {ws : List Word} {p q r : Word}

/-- **A face lacks the lists without its field.** -/
theorem lacks_face (T : Absent₃ ws (List.range 7) p q r) {a : Nat} (ha : a < 7) :
    Lacks (face a ws) ((left a [p, q, r]).map (List.map (lower a))) (List.range 6) :=
  ((T.at_ (Reuse.nodup_range _) a).map (lower_inj ha)).congr fun x => by rw [lowered a ha]

/-- **Without a field of the short list no list is lacking**, and the fields `2` to `5` have their order. -/
theorem whole_face (T : Short ws q r) {a : Nat} (ha : a < 3) :
    Rest.Surplus (face a ws) (List.range 6) [] ∧ Lacks (face a ws) [] (List.range 6) ∧
      ∀ x y, 2 ≤ x → x < y → y < 6 → [x, y] ∈ face a ws := by
  have a₇ : a < 7 := Nat.lt_trans ha (by decide)
  have e : left a [[0, 1, 2], q, r] = [] := by
    rw [left_cons_not ((by decide : ∀ x < 3, x ∈ [0, 1, 2]) a ha), left_cons_not (T.common a ha).1, left_cons_not (T.common a ha).2]
    rfl
  have L := lacks_face T.table a₇
  have S := (T.table.surplus.face (Reuse.nodup_range _) (fun b hb => (T.table.clean b hb).2) a).map
    ((Reuse.nodup_range _).sublist List.filter_sublist) (f := lower a) (fun b hb => by rw [e] at hb; cases hb)
    fun x _ y _ => lower_inj a₇ x y
  rw [e] at L S
  rw [lowered a a₇] at S
  refine ⟨S, L, fun x y h₂ hxy hy => (mem_face a₇ (List.forall_mem_cons.mpr ⟨Nat.lt_trans hxy hy,
    List.forall_mem_cons.mpr ⟨hy, List.forall_mem_nil _⟩⟩)).mpr ?_⟩
  exact T.pairs _ _ (by unfold raise; rw [ite_eq_right (by omega)]; omega) (raise_lt a a₇ x (Nat.lt_trans hxy hy) y hy hxy)
    (lower_raise a a₇ y hy).2.1

end

end Cleap.Trace.Obs.FieldsEnv.Seven
