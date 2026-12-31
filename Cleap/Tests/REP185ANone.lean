import Cleap.Tests.REP111Six
import Cleap.Tests.REP185Empty
import Cleap.Tests.REP185ACover
import Cleap.Tests.REP185ASearch0
import Cleap.Tests.REP185ASearch1
import Cleap.Tests.REP185ASearch2
import Cleap.Tests.REP185ASound
import Cleap.Tests.REP185ASteps0
import Cleap.Tests.REP185ASteps1
import Cleap.Tests.REP185ASteps2

/-!
# Cleap.Tests.REP185ANone: no table has an empty list and three absent ones (step REP185A)

doc/trace/REP185A.md; results in doc/reports/REPORT-REP185A.md.

* `checked`: the parts that the kernel checks, together.
* **`none_left`**: the extra lists of a table for seven fields are never the empty list and three absent ones.
* **`remains`**: step REP175A's three cases without that one.
-/

namespace Cleap.Tests.REP185A

open Cleap.Trace.Obs.FieldsEnv Bij Rest.Lists Pairs Open Open.Several Bare
open Absent (Word pos pos_inj pos_list)
open REP150 (S₆)
open REP111Six (real)

set_option maxRecDepth 100000

/-! ## All parts -/

/-- All steps of a state, in two parts. -/
theorem moved_all {i n : Nat} (h₁ : movedTo i n = true) (h₂ : movedFrom i n = true) :
    ∀ w ∈ (state i).2.2.2.2, steps (marksOf (state i)) (state i) w = true := fun w hw => by
  rw [← List.take_append_drop n (state i).2.2.2.2] at hw
  exact (List.mem_append.mp hw).elim (List.all_eq_true.mp h₁ w) (List.all_eq_true.mp h₂ w)

theorem fair_iff {i : Nat} (h : fair i = true) : named i = true ∧ ∀ w ∈ (state i).2.2.2.2, steps (marksOf (state i)) (state i) w = true :=
  (Bool.and_eq_true_iff.mp h).imp id fun h => List.all_eq_true.mp h

theorem fair_range {a n : Nat} (h : ((List.range n).map (· + a)).all fair = true) {i : Nat} (h₁ : a ≤ i) (h₂ : i < a + n) : fair i = true := by
  refine List.all_eq_true.mp h i (List.mem_map.mpr ⟨i - a, List.mem_range.mpr (by omega), by omega⟩)

theorem states_fair (i : Nat) (h : i < 190) :
    named i = true ∧ ∀ w ∈ (state i).2.2.2.2, steps (marksOf (state i)) (state i) w = true := by
  by_cases e₂ : i = 2
  · subst e₂; exact ⟨named_2, moved_all moved_2 moved_2'⟩
  by_cases e₃ : i = 3
  · subst e₃; exact ⟨named_3, moved_all moved_3 moved_3'⟩
  by_cases e₄ : i = 4
  · subst e₄; exact ⟨named_4, fun w hw => List.all_eq_true.mp moved_4 w hw⟩
  refine fair_iff ?_
  by_cases a : i < 2; · exact fair_range fair_0 (by omega) (by omega)
  by_cases a : i < 13; · exact fair_range fair_5 (by omega) (by omega)
  by_cases a : i < 15; · exact fair_range fair_13 (by omega) (by omega)
  by_cases a : i < 18; · exact fair_range fair_15 (by omega) (by omega)
  by_cases a : i < 24; · exact fair_range fair_18 (by omega) (by omega)
  by_cases a : i < 34; · exact fair_range fair_24 (by omega) (by omega)
  by_cases a : i < 45; · exact fair_range fair_34 (by omega) (by omega)
  by_cases a : i < 46; · exact fair_range fair_45 (by omega) (by omega)
  by_cases a : i < 72; · exact fair_range fair_46 (by omega) (by omega)
  by_cases a : i < 97; · exact fair_range fair_72 (by omega) (by omega)
  by_cases a : i < 157; · exact fair_range fair_97 (by omega) (by omega)
  exact fair_range fair_157 (by omega) (by omega)

theorem ends_all : ∀ {l : List Lesson}, (List.rec true (fun l _ r => Bool.rec false r (l.gap.blt 7 && (opened l).right S₆ 11)) l : Bool) = true →
    ∀ x ∈ l, x.gap < 7 ∧ (opened x).right S₆ 11 = true
  | y :: l, h, x, hx => by
    dsimp only at h
    cases e : (y.gap.blt 7 && (opened y).right S₆ 11) with
    | false => rw [e] at h; cases h
    | true =>
      rw [e] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact (Bool.and_eq_true_iff.mp e).imp Nat.blt_eq.mp id
      · exact ends_all h x hx

/-- **The searches end and the states are fair.** -/
theorem checked : Checked where
  named i h := (states_fair i h).1
  moved i h := (states_fair i h).2
  ends l hl := by
    have H {i n : Nat} (c : ends i n = true) (h : l ∈ (lessons.drop i).take n) := ends_all c l h
    have parts : lessons = [(0, 9), (9, 4), (13, 19), (32, 13), (45, 2), (47, 12), (59, 20), (79, 12), (91, 10), (101, 27), (128, 3), (131, 3), (134, 7),
      (141, 7), (148, 4), (152, 6), (158, 5)].flatMap fun (i, n) => (lessons.drop i).take n := rfl
    rw [parts] at hl
    simp only [List.flatMap_cons, List.flatMap_nil, List.mem_append, List.not_mem_nil, or_false] at hl
    rcases hl with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · exact H ends_0 h
    · exact H ends_9 h
    · exact H ends_13 h
    · exact H ends_32 h
    · exact H ends_45 h
    · exact H ends_47 h
    · exact H ends_59 h
    · exact H ends_79 h
    · exact H ends_91 h
    · exact H ends_101 h
    · exact H ends_128 h
    · exact H ends_131 h
    · exact H ends_134 h
    · exact H ends_141 h
    · exact H ends_148 h
    · exact H ends_152 h
    · exact H ends_158 h

/-- All orders of these classes end in searches. -/
theorem cover : ∀ t ∈ tails, ∀ t' : List Nat, t'.Perm t → t.length = 6 → route node lesson 12 2 (encode (7 :: t')) = true := fun t ht t' p l => by
  have H {i n : Nat} (c : covered i n = true) (h : t ∈ (tails.drop i).take n) : route node lesson 12 2 (encode (7 :: t')) = true :=
    of_every (of_every c t h) t' (l ▸ mem_orders p)
  have parts : tails = [(0, 6), (6, 7), (13, 5), (18, 3), (21, 3), (24, 3), (27, 2)].flatMap fun (i, n) => (tails.drop i).take n := by decide +kernel
  rw [parts] at ht
  simp only [List.flatMap_cons, List.flatMap_nil, List.mem_append, List.not_mem_nil, or_false] at ht
  rcases ht with h | h | h | h | h | h | h
  · exact H covered_0 h
  · exact H covered_6 h
  · exact H covered_13 h
  · exact H covered_18 h
  · exact H covered_21 h
  · exact H covered_24 h
  · exact H covered_27 h

/-! ## The first steps -/

/-- The words with one letter. -/
def singles : List Word := seven.map fun x => [x]

theorem start : (node 0).words = singles := by decide +kernel

/-- The first state has the arrangement of step REP111 for the letters 1 to 6. -/
theorem first_words : ∀ w ∈ (node 1).words, w ∈ singles ∨ w ∈ real.map (List.map Nat.succ) := by decide +kernel

/-- All tables for these letters have the words of state 2 under some names. Letter 0 keeps its name. -/
theorem first_way : ∃ w ∈ (node 1).ways, w.letters = [1, 2, 3, 4, 5, 6] ∧ ∀ k ∈ w.kids, k.1 = 2 ∧ k.2.1.head? = some 0 := by decide +kernel

theorem perm_seven {ρ : List Nat} (hn : ρ.Nodup) (hl : ρ.length = 7) (o : ∀ x ∈ ρ, x ∈ seven) : ρ.Perm seven :=
  perm_same hn (Reuse.nodup_range 7) fun x => ⟨o x, fun hx => Decidable.byContradiction fun n => by
    have := Cleap.Trace.Obs.length_le_of_nodup (List.nodup_cons.mpr ⟨n, hn⟩) (xs := seven) fun y hy => (List.mem_cons.mp hy).elim (fun e => e ▸ hx) (o y)
    rw [List.length_cons, hl] at this; exact absurd this (by decide)⟩

/-- Other names for presences. -/
theorem after_bits {ms : List Nat} (hl : ms.length = 7) {ρ : List Nat} (hρ : ρ.Perm seven) (h₀ : ρ.head? = some 0) {t : List Nat} (e : ms = 7 :: t) :
    ∃ t' : List Nat, t'.Perm t ∧ after (ms.map bits) ρ = (7 :: t').map bits := by
  subst e
  cases ρ with
  | nil => cases h₀
  | cons x ρ =>
    cases h₀
    have a : ∀ x ∈ 0 :: ρ, x < ((7 :: t).map bits).length := fun x hx => by
      rw [List.length_map, hl]; exact List.mem_range.mp (hρ.mem_iff.mp hx)
    refine ⟨ρ.map ((7 :: t).getD · 0), ?_, ?_⟩
    · have p : ((0 :: ρ).map ((7 :: t).getD · 0)).Perm (seven.map ((7 :: t).getD · 0)) := hρ.map _
      have e : seven.map ((7 :: t).getD · 0) = 7 :: t := by
        refine (List.ext_getElem (by rw [List.length_map, hl]; rfl) fun i h₁ h₂ => ?_)
        rw [List.getElem_map, List.getElem_range]
        exact (List.getElem_eq_getD (h := h₂) 0).symm
      rw [e] at p
      exact List.Perm.cons_inv p
    · show (0 :: ρ).map _ = ((0 :: ρ).map ((7 :: t).getD · 0)).map bits
      rw [List.map_map]
      refine List.map_congr_left fun x hx => ?_
      have hx := a x hx
      rw [← List.getElem_eq_getD (h := hx), List.getElem_map]
      exact congrArg bits (List.getElem_eq_getD (h := by rwa [List.length_map] at hx) 0)

/-- If letter 0 is a field of all lists, each has a letter outside of the others. -/
theorem free_six {t : List Nat} : free ((7 :: t).map bits) [1, 2, 3, 4, 5, 6] = true := by
  refine List.all_eq_true.mpr fun a ha => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
  refine List.any_eq_true.mpr ⟨0, List.mem_filter.mpr ⟨by decide, ?_⟩, by decide⟩
  have : ∀ j ∈ [0, 1, 2], (bits 7).getD j false = true := by decide
  exact this j hj

/-- **With the words of one letter and letter 0 in all lists, the table has the arrangement on the others.** -/
theorem arranged {t : List Nat} (hl : t.length = 6) (I : Is singles ((7 :: t).map bits))
    (H : ∀ t' : List Nat, t'.Perm t → ¬ Is (node 1).words ((7 :: t').map bits)) : False := by
  obtain ⟨ws, ss, T, c, l, e, hA⟩ := I
  have F := facet_fam T c l (Y := [1, 2, 3, 4, 5, 6]) (by decide) (by decide) (e ▸ free_six)
  refine REP111Six.has_real F fun σ hσ back all => ?_
  let ρ := 0 :: (List.range 6).map fun x => σ x + 1
  have hρ : ρ.Perm seven := by
    refine perm_seven (List.nodup_cons.mpr ⟨fun h => ?_, nodup_map (Reuse.nodup_range 6) fun x hx y hy e => hσ.inj x hx y hy (Nat.succ.inj e)⟩)
      (by show _ + 1 = 7; rw [List.length_map]; rfl) fun x hx => ?_
    · obtain ⟨_, _, e⟩ := List.mem_map.mp h; cases e
    · rcases List.mem_cons.mp hx with rfl | hx
      · decide
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact List.mem_range.mpr (Nat.succ_lt_succ (List.mem_range.mp (hσ.sub y hy)))
  have at_succ {x : Nat} (hx : x < 6) : ρ.getD (x + 1) 0 = σ x + 1 := by
    show ((List.range 6).map fun x => σ x + 1).getD x 0 = _
    rw [← List.getElem_eq_getD (h := by rwa [List.length_map, List.length_range]), List.getElem_map, List.getElem_range]
  have small : ∀ w ∈ (node 1).words, ∀ x ∈ w, x < 7 := by decide +kernel
  have J : Is (node 1).words (after ((7 :: t).map bits) ρ) := by
    refine Is.move (back := back) hρ ⟨ws, ss, T, c, l, e, fun _ hu => ?_⟩ small
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    rcases first_words w hw with h | h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      have : old ρ back [x] = [ρ.getD x 0] := by cases back <;> rfl
      rw [this]
      have hx : x < ρ.length := by rw [hρ.length_eq]; exact List.mem_range.mp hx
      rw [← List.getElem_eq_getD (h := hx)]
      exact hA _ (List.mem_map_of_mem (hρ.mem_iff.mp (List.getElem_mem _)))
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      have hv₆ : ∀ v ∈ real, ∀ x ∈ v, x < 6 := by decide +kernel
      obtain ⟨u, hu, e⟩ := List.mem_map.mp (all v hv)
      have e' : old ρ back (v.map Nat.succ) = (Reuse.named σ back v).map Nat.succ := by
        have : (v.map Nat.succ).map (ρ.getD · 0) = (v.map σ).map Nat.succ := by
          rw [List.map_map, List.map_map]
          exact List.map_congr_left fun x hx => at_succ (hv₆ v hv x hx)
        cases back with
        | false => exact this
        | true => exact (congrArg List.reverse this).trans List.map_reverse.symm
      have six : ∀ x < 6, name [1, 2, 3, 4, 5, 6] (x + 1) = x := by decide
      have back_ : ((Reuse.named σ back v).map Nat.succ).map (name [1, 2, 3, 4, 5, 6]) = Reuse.named σ back v := by
        rw [List.map_map]
        refine (List.map_congr_left fun x hx => six x ?_).trans (List.map_id _)
        have : x ∈ v.map σ := by cases back with | false => exact hx | true => exact List.mem_reverse.mp hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp this
        exact List.mem_range.mp (hσ.sub y (List.mem_range.mpr (hv₆ v hv y hy)))
      rw [e', ← (List.map_inj_right fun _ _ => name_inj _ _).mp (e.trans back_.symm)]
      exact (mem_keep.mp hu).1
  obtain ⟨t', p, e⟩ := after_bits (by show _ + 1 = 7; rw [hl]) hρ rfl rfl
  exact H t' p (e ▸ J)

/-- **No table has a common field of all three lists.** -/
theorem no_first {t : List Nat} (ht : t ∈ tails) : ¬ Is singles ((7 :: t).map bits) := fun I => by
  have six : ∀ t ∈ tails, t.length = 6 ∧ ∀ m ∈ t, m < 8 := by decide
  obtain ⟨hl, small⟩ := six t ht
  refine arranged hl I fun t₁ p₁ J => ?_
  obtain ⟨w, hw, hY, hk⟩ := first_way
  have h₁ : (7 :: t₁).length = 7 := by rw [List.length_cons, p₁.length_eq, hl]
  obtain ⟨k, hk', hρ, K⟩ := steps_sound (sound_all checked) (checked.moved 1 (by decide) w hw) (hY ▸ free_six) J
  obtain ⟨t₂, p₂, e⟩ := after_bits h₁ hρ (hk k hk').2 rfl
  have p := p₂.trans p₁
  rw [(hk k hk').1, e, ← decode_encode (by rw [List.length_cons, p.length_eq, hl]) fun m hm => (List.mem_cons.mp hm).elim (fun e => e ▸ by decide)
    fun hm => small m (p.mem_iff.mp hm)] at K
  exact none_of checked (cover t ht t₂ p hl) K

theorem no_other : ¬ Is singles ([0, 1, 1, 2, 2, 4, 4].map bits) := fun I => by
  rw [← start, ← decode_encode rfl (by decide)] at I
  exact none_of checked no_common I

/-! ## Any table -/

/-- The 30 classes of step REP185, one pattern each. -/
def classes : List (List Nat) := [0, 1, 1, 2, 2, 4, 4] :: tails.map (7 :: ·)

/-- **Each pattern of step REP185 is in one of the classes**, for some order of the lists and of the fields. -/
theorem in_classes : ∀ p ∈ REP185.rest, ∃ f ∈ REP185.orders, ∃ q ∈ classes, (p.map f).isPerm (q.map bits) = true := by decide +kernel

variable {α : Type} [DecidableEq α] {ws ss : List (List α)} {xs : List α}

/-- Another order of three lists. -/
theorem reorder (h₃ : ss.length = 3) (ys : List α) {f : List Bool → List Bool} (hf : f ∈ REP185.orders) :
    ∃ tt : List (List α), tt.Perm ss ∧ (pattern ys ss).map f = pattern ys tt := by
  match ss, h₃ with
  | [a, b, c], _ =>
    unfold REP185.orders at hf
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hf
    have ab (l : List (List α)) : (b :: a :: l).Perm (a :: b :: l) := .swap _ _ _
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨[a, b, c], .refl _, List.map_map⟩
    · exact ⟨[a, c, b], .cons _ (.swap _ _ _), List.map_map⟩
    · exact ⟨[b, a, c], .swap _ _ _, List.map_map⟩
    · exact ⟨[b, c, a], (List.Perm.cons b (.swap _ _ _)).trans (.swap _ _ _), List.map_map⟩
    · exact ⟨[c, a, b], (List.Perm.swap a c [b]).trans (.cons _ (.swap _ _ _)), List.map_map⟩
    · exact ⟨[c, b, a], (List.Perm.swap b c [a]).trans ((List.Perm.cons b (.swap _ _ _)).trans (.swap _ _ _)), List.map_map⟩

/-- **A table with fields of any type is one with the letters 0 to 6.** -/
theorem to_letters {ys : List α} (T : Table ws ss ys) (hy : ys.Nodup) (h₇ : ys.length = 7) (all : ∀ x, x ∈ ys)
    (c : ∀ a ∈ ss, a.Nodup ∧ ∀ x ∈ a, x ∈ ys) (h₃ : ss.length = 3) : Is singles (pattern ys ss) := by
  have inj : ∀ x y : α, pos x ys = pos y ys → x = y := fun x y => pos_inj (all x) (all y)
  have e : ys.map (pos · ys) = seven := by
    have := pos_list (s := 0) hy
    rw [h₇] at this
    exact ((List.map_congr_left fun x _ => (Nat.zero_add _).symm).trans this).trans List.range_eq_range'.symm
  have T' := T.map inj
  rw [e] at T'
  refine ⟨_, _, T', fun _ ha₀ => ?_, (List.length_map _).trans h₃, ?_, fun _ hw => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha₀
    refine ⟨nodup_map (c a ha).1 fun x _ y _ => inj x y, fun _ hx₀ => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx₀
    exact e ▸ List.mem_map_of_mem ((c a ha).2 x hx)
  · rw [← pattern_names inj ys ss, e]
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact T'.single hx

/-- **The extra lists of a table for seven fields are never the empty list and three absent ones**, if their pattern is one of step REP185's. -/
theorem none_left (E : Extras ws xs ([] :: ss)) (hx : xs.Nodup) (h₇ : xs.length = 7) (h₃ : ss.length = 3) (all : ∀ x, x ∈ xs) :
    ¬ ∃ ys : List α, ys.Perm xs ∧ pattern ys ss ∈ REP185.rest := by
  rintro ⟨ys, e, h⟩
  have hy := e.nodup_iff.mpr hx
  have c : ∀ a ∈ ss, a.Nodup ∧ ∀ x ∈ a, x ∈ ys := fun a ha =>
    ⟨(E.clean a (.tail _ ha)).1, fun x hx => e.mem_iff.mpr ((E.clean a (.tail _ ha)).2 x hx)⟩
  have long : ∀ a ∈ ss, 2 ≤ a.length := by
    have f := (List.mem_filter.mp (List.mem_filter.mp h).1).2
    rw [← h₃] at f
    exact ((fits_iff hy c).mp f).long
  have T := Table.of_extras E hx fun a ha n => by have := long a ha; rw [n] at this; cases this
  obtain ⟨f, hf, q, hq, p⟩ := in_classes _ h
  obtain ⟨tt, pt, et⟩ := reorder h₃ ys hf
  rw [et] at p
  obtain ⟨zs, pz, ez⟩ := order_of (of_perm p) rfl
  have ez : pattern zs tt = q.map bits := ez
  have pz' := pz.trans e
  have I := to_letters ((T.perm pt.symm).congr fun x => (pz'.mem_iff (a := x)).symm) (pz'.nodup_iff.mpr hx) (pz'.length_eq.trans h₇)
    (fun x => pz'.mem_iff.mpr (all x)) (fun a ha => ⟨(c a (pt.mem_iff.mp ha)).1, fun x hx => pz.mem_iff.mpr ((c a (pt.mem_iff.mp ha)).2 x hx)⟩)
    (pt.length_eq.trans h₃)
  rw [ez] at I
  rcases List.mem_cons.mp hq with rfl | hq
  · exact no_other I
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hq
    exact no_first ht I

/-- **Two of step REP175A's three cases are left**: four absent lists, or no four words that give the spare ones. -/
theorem remains (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (L : REP169.Left ws xs) :
    (∃ rs, rs.length = 4 ∧ Extras ws xs rs ∧ (∀ a ∈ rs, a ∉ ws) ∧ ∃ ys : List α, ys.Perm xs ∧ pattern ys rs ∈ REP175A.patterns) ∨
    (REP169.Open (Extra.spare ws xs) xs ∧ REP175A.Broken (Extra.spare ws xs) xs) := by
  rcases REP185.remains hx h₇ all L with h | ⟨ss, h₃, E, _, p⟩ | h
  · exact .inl h
  · exact (none_left E hx h₇ h₃ all p).elim
  · exact .inr h

/-! ## Controls -/

/-- **A search needs its certificate and its known words.** This one ends, but not without the last number of the certificate, without any
known word, or with a list of all six letters for the others. -/
theorem needs :
    let l := opened (lesson 2)
    (l.right S₆ 11, ({ l with cert := l.cert.dropLast } : Lesson).right S₆ 11, ({ l with words := [] } : Lesson).right S₆ 11,
      ({ l with lists := [[0, 1, 2, 3, 4, 5, 6].erase l.gap] } : Lesson).right S₆ 11) = (true, false, false, false) := by decide +kernel

/-- **A step needs a state for each of its tables**, and a certificate that finds them all. -/
theorem needs_kids :
    let s := state 0
    let test (f : Way → Way) := s.2.2.2.2.all fun w => steps (marksOf s) s (f w)
    (s.2.2.2.2.length, test id, test fun w => { w with kids := [] }, test fun w => { w with cert := [] }) = (1, true, false, false) := by decide +kernel

/-- **Other patterns don't end in searches**: three lists with letter 0 only, and one with lists of four letters that share only letter 0. -/
theorem others : route node lesson 12 2 (encode [7, 0, 0, 0, 0, 0, 0]) = false ∧ route node lesson 12 2 (encode [7, 1, 2, 3, 4, 5, 6]) = false := by
  decide +kernel

/-- Such tables exist for fewer fields: step REP185's one for four fields, whose absent list has all of them. -/
theorem four : ∃ (ws ss : List (List (Fin 4))) (xs : List (Fin 4)), xs.length = 4 ∧ ss.length = 1 ∧ Table ws ss xs :=
  ⟨_, _, _, rfl, rfl, Table.of_extras REP185.four_alone.1 (List.nodup_finRange 4) (by decide)⟩

end Cleap.Tests.REP185A

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Table.serving_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Table.serving_perm
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Table.of_extras' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Table.of_extras
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Table.within' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Table.within
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Table.congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Table.congr
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Table.perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Table.perm
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Table.mirror' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Table.mirror
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Table.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Table.map
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Table.each' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Table.each
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Table.most' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Table.most
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Table.single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Table.single
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Table.fam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Table.fam
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.in_words' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.in_words
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.again' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.again
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.clash_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.clash_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.left_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.left_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.Holds.add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.Holds.add
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.branch_new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.branch_new
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.another' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.another
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.step_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.step_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.walk_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.walk_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.load_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.load_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.refuted_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.refuted_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.nothing' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.nothing
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.perm_erase' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.perm_erase
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.of_perm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.of_perm
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.mem_heads' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.mem_heads
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.mem_orders' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.mem_orders
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.order_of' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.order_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.at_' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.at_
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.sets_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.sets_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.mem_fields' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.mem_fields
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.fields_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.fields_nodup
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.name_getD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.name_getD
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.getD_name' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.getD_name
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.name_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.name_word
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.Is.move' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.Is.move
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.facet_fam' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.facet_fam
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.marks_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.marks_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.plain_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.plain_iff
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.sound_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.sound_word
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.old_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.old_word
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.word₇' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.word₇
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.Is.keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.Is.keeps
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.Is.facet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.Is.facet
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.candidates_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.candidates_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.rest_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.rest_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.rest_length' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.rest_length
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.closed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.closed
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.column_bit' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.column_bit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.column_low' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.column_low
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.turnFrom_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.turnFrom_bit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.decode_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.decode_at
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.decode_turn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.decode_turn
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.encode_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.encode_bit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.decode_encode' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.decode_encode
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.forced_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.forced_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.of_one' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.of_one
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.of_every' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.of_every
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.both' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.both
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.route_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Bare.route_sound
/-- info: 'Cleap.Tests.REP185A.marks_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.marks_append
/-- info: 'Cleap.Tests.REP185A.marks_either' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.marks_either
/-- info: 'Cleap.Tests.REP185A.core_marks' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.core_marks
/-- info: 'Cleap.Tests.REP185A.marks_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.marks_of
/-- info: 'Cleap.Tests.REP185A.sound_core' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.sound_core
/-- info: 'Cleap.Tests.REP185A.sound_words' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.sound_words
/-- info: 'Cleap.Tests.REP185A.old_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.old_same
/-- info: 'Cleap.Tests.REP185A.named_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.named_iff
/-- info: 'Cleap.Tests.REP185A.child_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.child_sound
/-- info: 'Cleap.Tests.REP185A.steps_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.steps_sound
/-- info: 'Cleap.Tests.REP185A.beyond' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.beyond
/-- info: 'Cleap.Tests.REP185A.named_beyond' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.named_beyond
/-- info: 'Cleap.Tests.REP185A.sound_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.sound_all
/-- info: 'Cleap.Tests.REP185A.lesson_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.lesson_mem
/-- info: 'Cleap.Tests.REP185A.none_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.none_of
/-- info: 'Cleap.Tests.REP185A.no_common' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.no_common
/-- info: 'Cleap.Tests.REP185A.covered_0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.covered_0
/-- info: 'Cleap.Tests.REP185A.covered_6' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.covered_6
/-- info: 'Cleap.Tests.REP185A.covered_13' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.covered_13
/-- info: 'Cleap.Tests.REP185A.covered_18' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.covered_18
/-- info: 'Cleap.Tests.REP185A.covered_21' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.covered_21
/-- info: 'Cleap.Tests.REP185A.covered_24' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.covered_24
/-- info: 'Cleap.Tests.REP185A.covered_27' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.covered_27
/-- info: 'Cleap.Tests.REP185A.ends_0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.ends_0
/-- info: 'Cleap.Tests.REP185A.ends_9' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.ends_9
/-- info: 'Cleap.Tests.REP185A.ends_13' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.ends_13
/-- info: 'Cleap.Tests.REP185A.ends_32' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.ends_32
/-- info: 'Cleap.Tests.REP185A.ends_45' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.ends_45
/-- info: 'Cleap.Tests.REP185A.ends_47' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.ends_47
/-- info: 'Cleap.Tests.REP185A.ends_59' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.ends_59
/-- info: 'Cleap.Tests.REP185A.ends_79' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.ends_79
/-- info: 'Cleap.Tests.REP185A.ends_91' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.ends_91
/-- info: 'Cleap.Tests.REP185A.ends_101' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.ends_101
/-- info: 'Cleap.Tests.REP185A.ends_128' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.ends_128
/-- info: 'Cleap.Tests.REP185A.ends_131' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.ends_131
/-- info: 'Cleap.Tests.REP185A.ends_134' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.ends_134
/-- info: 'Cleap.Tests.REP185A.ends_141' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.ends_141
/-- info: 'Cleap.Tests.REP185A.ends_148' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.ends_148
/-- info: 'Cleap.Tests.REP185A.ends_152' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.ends_152
/-- info: 'Cleap.Tests.REP185A.ends_158' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.ends_158
/-- info: 'Cleap.Tests.REP185A.fair_0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.fair_0
/-- info: 'Cleap.Tests.REP185A.named_2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.named_2
/-- info: 'Cleap.Tests.REP185A.moved_2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.moved_2
/-- info: 'Cleap.Tests.REP185A.moved_2'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.moved_2'
/-- info: 'Cleap.Tests.REP185A.fair_18' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.fair_18
/-- info: 'Cleap.Tests.REP185A.named_3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.named_3
/-- info: 'Cleap.Tests.REP185A.moved_3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.moved_3
/-- info: 'Cleap.Tests.REP185A.moved_3'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.moved_3'
/-- info: 'Cleap.Tests.REP185A.named_4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.named_4
/-- info: 'Cleap.Tests.REP185A.moved_4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.moved_4
/-- info: 'Cleap.Tests.REP185A.fair_5' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.fair_5
/-- info: 'Cleap.Tests.REP185A.fair_13' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.fair_13
/-- info: 'Cleap.Tests.REP185A.fair_15' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.fair_15
/-- info: 'Cleap.Tests.REP185A.fair_24' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.fair_24
/-- info: 'Cleap.Tests.REP185A.fair_34' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.fair_34
/-- info: 'Cleap.Tests.REP185A.fair_45' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.fair_45
/-- info: 'Cleap.Tests.REP185A.fair_46' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.fair_46
/-- info: 'Cleap.Tests.REP185A.fair_72' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.fair_72
/-- info: 'Cleap.Tests.REP185A.fair_97' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.fair_97
/-- info: 'Cleap.Tests.REP185A.fair_157' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.fair_157
/-- info: 'Cleap.Tests.REP185A.good₃' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.good₃
/-- info: 'Cleap.Tests.REP185A.good₄' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.good₄
/-- info: 'Cleap.Tests.REP185A.moved_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.moved_all
/-- info: 'Cleap.Tests.REP185A.fair_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.fair_iff
/-- info: 'Cleap.Tests.REP185A.fair_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.fair_range
/-- info: 'Cleap.Tests.REP185A.states_fair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.states_fair
/-- info: 'Cleap.Tests.REP185A.ends_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.ends_all
/-- info: 'Cleap.Tests.REP185A.checked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.checked
/-- info: 'Cleap.Tests.REP185A.cover' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.cover
/-- info: 'Cleap.Tests.REP185A.start' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.start
/-- info: 'Cleap.Tests.REP185A.first_words' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.first_words
/-- info: 'Cleap.Tests.REP185A.first_way' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.first_way
/-- info: 'Cleap.Tests.REP185A.perm_seven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.perm_seven
/-- info: 'Cleap.Tests.REP185A.after_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.after_bits
/-- info: 'Cleap.Tests.REP185A.free_six' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.free_six
/-- info: 'Cleap.Tests.REP185A.arranged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.arranged
/-- info: 'Cleap.Tests.REP185A.no_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.no_first
/-- info: 'Cleap.Tests.REP185A.no_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.no_other
/-- info: 'Cleap.Tests.REP185A.in_classes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.in_classes
/-- info: 'Cleap.Tests.REP185A.reorder' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.reorder
/-- info: 'Cleap.Tests.REP185A.to_letters' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.to_letters
/-- info: 'Cleap.Tests.REP185A.none_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.none_left
/-- info: 'Cleap.Tests.REP185A.remains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.remains
/-- info: 'Cleap.Tests.REP185A.needs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.needs
/-- info: 'Cleap.Tests.REP185A.needs_kids' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.needs_kids
/-- info: 'Cleap.Tests.REP185A.others' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.others
/-- info: 'Cleap.Tests.REP185A.four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP185A.four
