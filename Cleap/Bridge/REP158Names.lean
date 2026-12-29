import Cleap.Bridge.REP149Seven
import Cleap.Bridge.REP151Short

/-!
# Cleap.Bridge.REP158Names: names for a table with the empty list and two absent lists, and how often it serves a demand (step REP158)

doc/TASK-LEAN-AFTER-1379.md; doc/DESIGN.md D24, D33, Q22. The extra lists of a table are the empty one and two absent lists (`With₀`, step
REP141).

* **`With₀.listed`**: any listing of the fields gives them the numbers `0`, `1` and so on, and the table is such a table again.
* **`With₀.face_of`**: without a field that neither list has, it is such a table too.
* **`Surplus.served`**: how many of the possible tails for a demand are there. It is one more than the number of extra lists that serve it.
* **`reverse_of`**: if both lists have just the fields `0`, `1` and `2`, and one is `0 1 2`, then the other is `2 1 0`, and all four other
  orders are tails.
-/

namespace Cleap.Trace.Obs.FieldsEnv.Rest

open Absent (Word pos)

section
variable {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs ys p q : List α}

/-- **The numbers of the fields along a listing.** -/
theorem With₀.listed (h : With₀ ws xs p q) (hx : xs.Nodup) (P : ys.Perm xs) {n : Nat} (hn : xs.length = n) :
    With₀ (ws.map (List.map fun x => pos x ys)) (List.range n) (p.map fun x => pos x ys) (q.map fun x => pos x ys) := by
  have hf : ∀ x ∈ xs, ∀ y ∈ xs, pos x ys = pos y ys → x = y := fun x hx y hy =>
    Absent.pos_inj (P.mem_iff.mpr hx) (P.mem_iff.mpr hy)
  have e : ys.map (fun x => pos x ys) = List.range n := by
    have h := Absent.pos_list (s := 0) (P.nodup_iff.mpr hx)
    rw [P.length_eq, hn] at h
    exact (List.map_congr_left fun _ _ => (Nat.zero_add _).symm).trans (h.trans List.range_eq_range'.symm)
  have m {x : Nat} : x ∈ xs.map (fun x => pos x ys) ↔ x ∈ List.range n := by rw [← e, (P.map _).mem_iff]
  have S := h.surplus.map hx h.over hf
  have out {a : List α} (ha : ∀ x ∈ a, x ∈ xs) (no : a ∉ ws) : a.map (fun x => pos x ys) ∉ ws.map (List.map fun x => pos x ys) := fun hw =>
    have ⟨_, hv, e⟩ := List.mem_map.mp hw
    no (names_inj hf (h.surplus.over _ hv) ha e ▸ hv)
  refine ⟨⟨S.nodup, fun w hw x hx => m.mp (S.over w hw x hx), fun a ha => (S.all a (m.mpr ha)).trans (.append_left _
      (Extra.same_perm (Extra.targets_nodup (Reuse.nodup_range _) a) (Extra.targets_nodup (nodup_map hx hf) a) fun u => ?_))⟩,
    List.pairwise_map.mpr (h.distinct.imp_of_mem fun ha hb ne e => ne (names_inj hf (h.surplus.over _ ha) (h.surplus.over _ hb) e)),
    fun a ha => ?_, out (h.clean p (.head _)).2 h.absent.1, out (h.clean q (.tail _ (.head _))).2 h.absent.2⟩
  · rw [Extra.mem_targets, Extra.mem_targets]
    exact and_congr Iff.rfl (forall_congr' fun x => imp_congr Iff.rfl (and_congr m Iff.rfl))
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp (show a ∈ [p, q].map (List.map fun x => pos x ys) from ha)
    obtain ⟨n, o⟩ := h.clean b hb
    refine ⟨nodup_map n fun x hx y hy => hf x (o x hx) y (o y hy), fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact m.mp (List.mem_map.mpr ⟨y, o y hy, rfl⟩)

/-- **Without a field that neither list has**, both are still absent. -/
theorem With₀.face_of (h : With₀ ws xs p q) (hx : xs.Nodup) {x : α} (hp : x ∉ p) (hq : x ∉ q) :
    With₀ (FieldsEnv.keep (without x xs) ws) (without x xs) p q := by
  have F := h.surplus.face hx h.over x
  rw [left_cons_of hp, left_cons_of hq, left_cons_of List.not_mem_nil, show left x ([] : List (List α)) = [] from rfl] at F
  refine ⟨F, h.distinct.sublist List.filter_sublist, fun a ha => ?_, fun hw => h.absent.1 (mem_keep.mp hw).1,
    fun hw => h.absent.2 (mem_keep.mp hw).1⟩
  obtain ⟨n, o⟩ := h.clean a ha
  refine ⟨n, fun y hy => mem_without.mpr ⟨o y hy, fun e => ?_⟩⟩
  rcases List.mem_cons.mp ha with rfl | ha
  · exact hp (e ▸ hy)
  · exact hq (e ▸ List.mem_singleton.mp ha ▸ hy)

/-- How many of these lists are tails. -/
def there (ws : List (List α)) (l : List (List α)) : Nat := (l.filter fun w => decide (w ∈ ws)).length

/-- **How often a demand is served.** `sv` are the lists that can serve it. -/
theorem Surplus.served (S : Surplus ws xs rs) (hx : xs.Nodup) (hd : ws.Nodup) {m : α} (hm : m ∈ xs) {u : List α} (hu : u.Nodup)
    (ou : ∀ x ∈ u, x ∈ xs ∧ x ≠ m) {sv : List (List α)} (hs : sv.Nodup) (all : ∀ w : List α, w.Nodup → without m w = u → w ∈ sv)
    (only : ∀ w ∈ sv, without m w = u) : there ws sv = (rs.map (without m)).count u + 1 := by
  have e := (S.all m hm).count_eq u
  have one : (Extra.targets xs m).count u = 1 := by
    have hu := Extra.mem_targets.mpr ⟨hu, ou⟩
    have f := Bij.perm_front hu
    have n := (List.nodup_cons.mp (f.nodup_iff.mp (Extra.targets_nodup hx m))).1
    rw [f.count_eq, List.count_cons_self, List.count_eq_zero.mpr n]
  rw [List.count_append, one, List.count, List.countP_map, List.countP_eq_length_filter] at e
  refine Eq.trans (Extra.same_length (hs.sublist List.filter_sublist) (hd.sublist List.filter_sublist) fun w => ?_) e
  rw [List.mem_filter, List.mem_filter, decide_eq_true_iff]
  exact ⟨fun ⟨h, hw⟩ => ⟨hw, beq_iff_eq.mpr (only w h)⟩, fun ⟨hw, h⟩ => ⟨all w (S.nodup w hw) (beq_iff_eq.mp h), hw⟩⟩

end

/-! ## Three common fields and no others -/

section
variable {ws : List Word}

/-- Whether a list is a tail, as a number. -/
def is (ws : List Word) (w : Word) : Nat := there ws [w]

theorem there_cons {w : Word} {l : List Word} : there ws (w :: l) = is ws w + there ws l := by
  unfold is there
  rw [List.filter_cons, List.filter_cons]
  by_cases h : w ∈ ws
  · rw [decide_eq_true h, ite_eq_left rfl, ite_eq_left rfl]; exact Nat.add_comm ..
  · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]; exact (Nat.zero_add _).symm

theorem is_cases (ws : List Word) (w : Word) : (is ws w = 1 ∧ w ∈ ws) ∨ (is ws w = 0 ∧ w ∉ ws) := by
  unfold is there
  rw [List.filter_cons]
  by_cases h : w ∈ ws
  · rw [decide_eq_true h, ite_eq_left rfl]; exact .inl ⟨rfl, h⟩
  · rw [decide_eq_false h, ite_eq_right Bool.false_ne_true]; exact .inr ⟨rfl, h⟩

/-- The three kinds of demands that matter here. -/
theorem demands {xs : List Nat} {rs : List Word} (S : Surplus ws xs rs) (hx : xs.Nodup) (hd : ws.Nodup) {m a b : Nat}
    (hs : ∀ x ∈ [m, a, b], x ∈ xs) (hn : [m, a, b].Nodup) :
    is ws [] + is ws [m] = (rs.map (without m)).count [] + 1 ∧
    is ws [a] + (is ws [m, a] + is ws [a, m]) = (rs.map (without m)).count [a] + 1 ∧
    is ws [a, b] + (is ws [m, a, b] + (is ws [a, m, b] + is ws [a, b, m])) = (rs.map (without m)).count [a, b] + 1 := by
  obtain ⟨h₁, h₂⟩ := List.nodup_cons.mp hn
  have ma : a ≠ m := fun e => h₁ (e ▸ .head _)
  have mb : b ≠ m := fun e => h₁ (e ▸ .tail _ (.head _))
  have ab : a ≠ b := fun e => (List.nodup_cons.mp h₂).1 (e ▸ .head _)
  have hm := hs m (.head _)
  have ha := hs a (.tail _ (.head _))
  have hb := hs b (.tail _ (.tail _ (.head _)))
  have nil : without m ([] : Word) = [] := rfl
  refine ⟨?_, ?_, ?_⟩
  · have := S.served hx hd hm (u := []) .nil nofun (sv := [[], [m]]) (by simp) (fun w hw e => ?_) (fun w hw => ?_)
    · rwa [there_cons] at this
    · rcases put_in hw e with rfl | ⟨r, t, e', rfl⟩
      · exact .head _
      · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp e'.symm
        exact .tail _ (.head _)
    · rcases List.mem_cons.mp hw with rfl | hw
      · rfl
      · rw [List.mem_singleton.mp hw, without_same]; rfl
  · have := S.served hx hd hm (u := [a]) (List.nodup_cons.mpr ⟨nofun, .nil⟩) (fun x hx => List.mem_singleton.mp hx ▸ ⟨ha, ma⟩)
      (sv := [[a], [m, a], [a, m]]) (by simp [ma, ma.symm]) (fun w hw e => ?_) (fun w hw => ?_)
    · rwa [there_cons, there_cons] at this
    · rcases Bij.Lone.from_one hw e with rfl | rfl | rfl <;> simp
    · rcases List.mem_cons.mp hw with rfl | hw
      · rw [without_other ma, nil]
      rcases List.mem_cons.mp hw with rfl | hw
      · rw [without_same, without_other ma, nil]
      · rw [List.mem_singleton.mp hw, without_other ma, without_same, nil]
  · have := S.served hx hd hm (u := [a, b]) h₂ (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ⟨ha, ma⟩
        · exact List.mem_singleton.mp hx ▸ ⟨hb, mb⟩)
      (sv := [[a, b], [m, a, b], [a, m, b], [a, b, m]]) (by simp [ma, ma.symm, mb, mb.symm]) (fun w hw e => ?_) (fun w hw => ?_)
    · rwa [there_cons, there_cons, there_cons] at this
    · rcases Bij.Lone.from_two hw e with rfl | rfl | rfl | rfl <;> simp
    · rcases List.mem_cons.mp hw with rfl | hw
      · rw [without_other ma, without_other mb, nil]
      rcases List.mem_cons.mp hw with rfl | hw
      · rw [without_same, without_other ma, without_other mb, nil]
      rcases List.mem_cons.mp hw with rfl | hw
      · rw [without_other ma, without_same, without_other mb, nil]
      · rw [List.mem_singleton.mp hw, without_other ma, without_other mb, without_same, nil]

/-- All orders of three fields. -/
def orders : List Word := [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]]

theorem mem_orders {q : Word} (hn : q.Nodup) (h₃ : q.length = 3) (hs : ∀ x ∈ q, x < 3) : q ∈ orders := by
  match q, h₃ with
  | [a, b, c], _ =>
    have ha := List.mem_range.mpr (hs a (.head _))
    have hb := List.mem_range.mpr (hs b (.tail _ (.head _)))
    have hc := List.mem_range.mpr (hs c (.tail _ (.tail _ (.head _))))
    exact (by decide : ∀ a ∈ List.range 3, ∀ b ∈ List.range 3, ∀ c ∈ List.range 3, ¬ [a, b, c].Nodup ∨ [a, b, c] ∈ orders) a ha b hb c hc
      |>.resolve_left (absurd hn)

/-- **The other list is `2 1 0`, and the four other orders are tails.** -/
theorem reverse_of {n : Nat} {q : Word} (T : With₀ ws (List.range n) [0, 1, 2] q) (h₃ : 3 ≤ n) (hl : q.length = 3) (hq : ∀ x ∈ q, x < 3) :
    q = [2, 1, 0] ∧ ∀ w ∈ [[0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1]], w ∈ ws := by
  have hx := Reuse.nodup_range n
  have D (m a b : Nat) (hs : ∀ x ∈ [m, a, b], x < 3) (hn : [m, a, b].Nodup) := demands T.surplus hx T.distinct (m := m) (a := a) (b := b)
    (fun x hx => List.mem_range.mpr (Nat.lt_of_lt_of_le (hs x hx) h₃)) hn
  have d₁ := D 0 1 2 (by decide) (by decide)
  have d₂ := D 0 2 1 (by decide) (by decide)
  have d₃ := D 1 0 2 (by decide) (by decide)
  have d₄ := D 1 2 0 (by decide) (by decide)
  have d₅ := D 2 0 1 (by decide) (by decide)
  have d₆ := D 2 1 0 (by decide) (by decide)
  have p₀ := (is_cases ws [0, 1, 2]).resolve_left fun h => T.absent.1 h.2
  have q₀ := (is_cases ws q).resolve_left fun h => T.absent.2 h.2
  have m := mem_orders (T.clean q (.tail _ (.head _))).1 hl hq
  have le (w : Word) : is ws w ≤ 1 := (is_cases ws w).elim (fun h => Nat.le_of_eq h.1) fun h => h.1 ▸ Nat.zero_le 1
  have c₀ := le []
  have c₁ := le [0]
  have c₂ := le [1]
  have c₃ := le [2]
  have k₁ := le [0, 2, 1]
  have k₂ := le [1, 0, 2]
  have k₃ := le [1, 2, 0]
  have k₄ := le [2, 0, 1]
  have yes {w : Word} (h : is ws w ≠ 0) : w ∈ ws := ((is_cases ws w).resolve_right fun e => h e.1).2
  -- For each order the demands are equations. Only for `2 1 0` they have a solution.
  simp only [orders, List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [without] at d₁ d₂ d₃ d₄ d₅ d₆ <;> clear D T hl hq hx le
  · omega
  · omega
  · omega
  · omega
  · omega
  · refine ⟨rfl, List.forall_mem_cons.mpr ⟨yes ?_, List.forall_mem_cons.mpr ⟨yes ?_, List.forall_mem_cons.mpr ⟨yes ?_,
      List.forall_mem_cons.mpr ⟨yes ?_, List.forall_mem_nil _⟩⟩⟩⟩⟩ <;> omega

end

end Cleap.Trace.Obs.FieldsEnv.Rest
