import Cleap.Tests.REP100Cases
import Cleap.Tests.REP112Data

/-!
# Cleap.Tests.REP112Four: two surplus lists have at most three common fields (step REP112)

doc/TASK-LEAN-AFTER-1033.md; results in doc/reports/REPORT-REP112.md. `p` and `q` are the two lists of a surplus as in step
REP100, for seven fields or more.

* **`forced_only`**: with a template of step REP94 in the table, a tail that lacks one of the four missing fields is one of
  its 973.
* **`no_table`**: no table for `0` to `6` has such a template and at most two lists of surplus, each with the four fields.
* **`three_common`**: so `p` and `q` have at most three common fields. They may be equal, or in the table. `seven`: the same
  for the 1,959 tails of step REP100.
-/

namespace Cleap.Tests.REP112

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest
open Cleap.Trace.Obs.FieldsEnv.Absent (Word Kind Upto upto)
open Cleap.Tests.REP94 (early late words reached two_kinds)

attribute [-instance] Fin.instLinearOrderPackage

/-! ## A template in the table -/

section
variable {k : Kind} (hk : k ∈ [early, late]) {ws : List Word} (hs : ∀ v ∈ words [] k, v ∈ ws)
  (ht : ∀ c ∈ missing k, Tight (keep (without c (Upto 6)) ws) (without c (Upto 6)))
include hk hs ht

/-- **A tail that lacks a missing field of the template is one of the template.** -/
theorem forced_only {v : Word} (hv : v ∈ ws) (ho : ∀ x ∈ v, x ∈ Upto 6) {c : Nat} (hc : c ∈ missing k) (hn : c ∉ v) :
    v ∈ words [] k := by
  have le : ∀ k ∈ [early, late], ∀ c ∈ missing k, c ≤ 6 ∧ ∃ m ∈ Upto 6, m ≠ c := by decide
  obtain ⟨hc₆, m, hm, ne⟩ := le k hk c hc
  have T := (reached k hk c hc₆).mpr hc
  have hvk : v ∈ keep (without c (Upto 6)) ws := mem_keep.mpr ⟨hv, fun x hx => mem_without.mpr ⟨ho x hx, fun e => hn (e ▸ hx)⟩⟩
  have hm : m ∈ without c (Upto 6) := mem_without.mpr ⟨hm, ne⟩
  have T' := ht c hc
  obtain ⟨u, hu, e⟩ := T.each m hm (without m v) (without_nodup (T'.nodup v hvk)) fun x hx =>
    ⟨T'.over v hvk x (mem_without.mp hx).1, (mem_without.mp hx).2⟩
  obtain ⟨hu, hu'⟩ := mem_keep.mp hu
  exact T'.once m hm u (mem_keep.mpr ⟨hs u hu, hu'⟩) v hvk e ▸ hu

/-- **Four tight faces leave no table with one or two lists too many.** -/
theorem no_table {ys : List Nat} {y : Nat → Word → Int} (g : Good k (words [] k) ys y) (hy : ys.Nodup) (hl : ys.length ≤ 6)
    (hyx : ∀ x ∈ ys, x ∈ Upto 6) {rs : List Word} (S : Surplus ws (Upto 6) rs) (h₂ : rs.length ≤ 2)
    (hn : ∀ r ∈ rs, r.Nodup) (hr : ∀ r ∈ rs, ∀ c ∈ missing k, c ∈ r) : False := by
  have S' := S.keep (Absent.range_nodup 7) hy hyx
  have hF : (keep ys (words [] k)).Nodup := (Absent.fresh_iff (templates k hk).1).1.sublist List.filter_sublist
  obtain ⟨R, p⟩ := Extra.cover_perm (L := keep ys ws) hF fun v hv =>
    mem_keep.mpr ⟨hs v (mem_keep.mp hv).1, (mem_keep.mp hv).2⟩
  have six {v : Word} (hv : v.Nodup) (ho : ∀ x ∈ v, x ∈ ys) : v ∈ seqs ys 6 :=
    mem_seqs_of hv ho (Nat.le_trans (length_le_of_nodup hv ho) hl)
  have b := S'.prune y p (s := 2020) (fun v hv => ?_) fun r hr' => ?_
  · have h := g.heavy
    have : (keep ys rs).length ≤ 2 := Nat.le_trans (List.length_filter_le ..) h₂
    omega
  · have hvW := p.mem_iff.mpr (List.mem_append_right _ hv)
    obtain ⟨hvw, hvy⟩ := mem_keep.mp hvW
    refine (g.bound v (six (S.nodup v hvw) hvy) fun c hc => Decidable.byContradiction fun no => ?_).2
    -- otherwise it is in the template, and then twice in a tight face
    have hvF := mem_keep.mpr ⟨forced_only hk hs ht hvw (S.over v hvw) hc no, hvy⟩
    have d := (ht c hc).distinct
    have two : 2 ≤ (keep ys ws).count v := by
      rw [p.count_eq, List.count_append]
      exact Nat.add_le_add (List.count_pos_iff.mpr hvF) (List.count_pos_iff.mpr hv)
    have one := List.nodup_iff_count.mp d v
    have e₁ : (keep ys ws).count v ≤ ws.count v := List.Sublist.count_le _ List.filter_sublist
    have e₂ : (keep (without c (Upto 6)) ws).count v = ws.count v := List.count_filter <|
      List.all_eq_true.mpr fun x hx => decide_eq_true (mem_without.mpr ⟨S.over v hvw x hx, fun e => no (e ▸ hx)⟩)
    omega
  · obtain ⟨hr', ho⟩ := mem_keep.mp hr'
    exact (g.bound r (six (hn r hr') ho) (hr r hr')).1

end

/-! ## Seven fields or more -/

section
variable {α : Type} [DecidableEq α]

/-- A tail of a template is one of a face. -/
theorem of_words {v : Word} : ∀ {k : Kind} {seen : List Nat}, v ∈ words seen k → ∃ b ∈ k, ∃ i, Kind.word REP74.six 6 b.1 b.2 i = v
  | (m, b) :: k, seen, h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨i, _, e⟩ := List.mem_map.mp (List.mem_filter.mp h).1
      exact ⟨(m, b), List.mem_cons_self, i, e⟩
    · obtain ⟨b, hb, h⟩ := of_words h
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

/-- Four fields and three others. -/
theorem seven_of {xs w : List α} (hx : xs.Nodup) (hl : 7 ≤ xs.length) (hw : w.Nodup) (ho : ∀ x ∈ w, x ∈ xs) (h₄ : w.length = 4) :
    ∃ ys : List α, ys.Nodup ∧ ys.length = 7 ∧ (∀ x ∈ w, x ∈ ys) ∧ ∀ y ∈ ys, y ∈ xs := by
  have hr : (xs.filter fun x => decide (x ∉ w)).Nodup := hx.sublist List.filter_sublist
  have hq : (w ++ xs.filter fun x => decide (x ∉ w)).Nodup := List.nodup_append.mpr
    ⟨hw, hr, fun x hx y hy e => of_decide_eq_true (List.mem_filter.mp hy).2 (e ▸ hx)⟩
  have P := length_le_of_nodup hx fun x hx => (by
    by_cases e : x ∈ w
    · exact List.mem_append.mpr (.inl e)
    · exact List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨hx, decide_eq_true e⟩)) :
        x ∈ w ++ xs.filter fun x => decide (x ∉ w))
  rw [List.length_append] at P
  refine ⟨w ++ (xs.filter fun x => decide (x ∉ w)).take 3, hq.sublist ((List.Sublist.refl _).append (List.take_sublist _ _)), ?_,
    fun x hx => List.mem_append.mpr (.inl hx), fun y hy => ?_⟩
  · rw [List.length_append, List.length_take]; omega
  · rcases List.mem_append.mp hy with h | h
    · exact ho y h
    · exact (List.mem_filter.mp (List.mem_of_mem_take h)).1

/-- For exactly seven fields that are all there are. -/
theorem no_seven {ws rs : List (List α)} {xs ms : List α} (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs)
    (S : Surplus ws xs rs) (ho : [] ∈ ws) (h₂ : rs.length ≤ 2) (hn : ∀ r ∈ rs, r.Nodup) (hd : ms.Nodup)
    (h₄ : ms.length = 4) (hr : ∀ r ∈ rs, ∀ m ∈ ms, m ∈ r) : False := by
  have long (m : α) : 2 ≤ (without m xs).length := by
    have := without_length hx (all m); omega
  obtain ⟨g, hg, k, hk, hm, hw⟩ := two_kinds hx h₇ all hd h₄ fun m hm =>
    (face_tight S hx ho (fun _ _ x _ => all x) (long m)).mpr fun r hr' => hr r hr' m hm
  -- the names back, from the fields to `0` to `6`
  have hgn : ((Upto 6).map g).Nodup := nodup_names (xs := Upto 6) (fun x hx y hy => hg x (upto.mp hx) y (upto.mp hy))
    (Absent.range_nodup 7) fun _ h => h
  generalize hL : (Upto 6).map g = L at hgn
  have list : L.map (fun x => 0 + Absent.pos x L) = Upto 6 := by
    rw [Absent.pos_list hgn, ← hL, List.length_map]; rfl
  generalize (fun x => 0 + Absent.pos x L) = f at list
  have back : ∀ x ∈ Upto 6, f (g x) = x := by
    rw [← hL, List.map_map] at list
    exact List.map_inj_left.mp (list.trans (List.map_id _).symm)
  have mem (x : α) : x ∈ L := Decidable.byContradiction fun no => by
    have := length_le_of_nodup (List.nodup_cons.mpr ⟨no, hgn⟩) fun y _ => all y
    rw [List.length_cons, ← hL, List.length_map, h₇] at this
    exact absurd this (by decide)
  have inj : ∀ x ∈ L, ∀ y ∈ L, f x = f y → x = y := fun x hx y hy e => by
    rw [← hL] at hx hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
    rw [back i hi, back j hj] at e
    rw [e]
  have S' := (S.keep hx hgn fun x _ => all x).map hgn (fun r hr' => (mem_keep.mp hr').2) inj
  rw [list] at S'
  have hr' : ∀ r ∈ (keep L rs).map (List.map f), r.Nodup ∧ ∀ c ∈ missing k, c ∈ r := fun r₀ h₀ => by
    obtain ⟨r, h, rfl⟩ := List.mem_map.mp h₀
    obtain ⟨h, ho⟩ := mem_keep.mp h
    refine ⟨nodup_names inj (hn r h) ho, fun c hc => ?_⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
    have le : ∀ k ∈ [early, late], ∀ b ∈ k, b.1 ∈ Upto 6 := by decide
    exact List.mem_map.mpr ⟨g b.1, hr r h _ ((hm _).mpr (List.mem_map.mpr ⟨b, hb, rfl⟩)), back _ (le k hk b hb)⟩
  have len : ((keep L rs).map (List.map f)).length ≤ 2 := by
    rw [List.length_map]; exact Nat.le_trans (List.length_filter_le ..) h₂
  have hs : ∀ v ∈ words [] k, v ∈ (keep L ws).map (List.map f) := fun v hv => by
    obtain ⟨b, hb, i, e⟩ := of_words hv
    have := hw b hb i
    rw [e] at this
    refine List.mem_map.mpr ⟨v.map g, mem_keep.mpr ⟨this, fun x _ => mem x⟩, ?_⟩
    rw [List.map_map]
    refine (List.map_congr_left fun x hx => ?_).trans (List.map_id v)
    exact back x (upto.mpr (Nat.le_of_ble_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp (templates k hk).2 v hv) x hx)))
  have ht : ∀ c ∈ missing k, Tight (keep (without c (Upto 6)) ((keep L ws).map (List.map f))) (without c (Upto 6)) :=
    fun c hc => (face_tight S' (Absent.range_nodup 7) (List.mem_map.mpr ⟨[], mem_keep.mpr ⟨ho, nofun⟩, rfl⟩)
      (fun r h x hx => by
        obtain ⟨r, h, rfl⟩ := List.mem_map.mp h
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        exact list ▸ List.mem_map_of_mem (mem y))
      ((by decide : ∀ k ∈ [early, late], ∀ c ∈ missing k, 2 ≤ (without c (Upto 6)).length) k hk c hc)).mpr
        fun r h => (hr' r h).2 c hc
  have no {ys : List Nat} {y : Nat → Word → Int} (G : Good k (words [] k) ys y) (hy : ys.Nodup) (hl : ys.length ≤ 6)
      (hyx : ∀ x ∈ ys, x ∈ Upto 6) : False :=
    no_table hk hs ht G hy hl hyx S' len (fun r h => (hr' r h).1) fun r h => (hr' r h).2
  rcases List.mem_cons.mp hk with rfl | hk
  · exact no early_good (by decide) (by decide) (by decide)
  · cases List.mem_singleton.mp hk
    exact no late_good (by decide) (by decide) (by decide)

/-- **For seven fields or more**, a table with at most two lists too many: they don't all have the same four fields. -/
theorem no_four {ws rs : List (List α)} {xs ms : List α} (hx : xs.Nodup) (h₇ : 7 ≤ xs.length) (S : Surplus ws xs rs)
    (ho : [] ∈ ws) (h₂ : rs.length ≤ 2) (hn : ∀ r ∈ rs, r.Nodup) (hd : ms.Nodup) (hs : ∀ m ∈ ms, m ∈ xs)
    (h₄ : ms.length = 4) : ¬ ∀ r ∈ rs, ∀ m ∈ ms, m ∈ r := fun hr => by
  obtain ⟨ys, hy, hl, hm, hyx⟩ := seven_of hx h₇ hd hs h₄
  -- the names `0` to `6` in the type of seven numbers
  let f : α → Fin 7 := fun x => ⟨(0 + Absent.pos x ys) % 7, Nat.mod_lt _ (by decide)⟩
  have hp : ∀ x ∈ ys, (f x).val = 0 + Absent.pos x ys := fun x hx => Nat.mod_eq_of_lt (by
    have := Absent.pos_list (s := 0) hy ▸ List.mem_map_of_mem (f := fun x => 0 + Absent.pos x ys) hx
    have := (List.mem_range'_1.mp this).2
    rwa [hl] at this)
  have inj : ∀ x ∈ ys, ∀ y ∈ ys, f x = f y → x = y := fun x hx y hy' e => Absent.pos_inj hx hy' <| by
    have e := congrArg Fin.val e
    rw [hp x hx, hp y hy'] at e
    exact Nat.add_left_cancel e
  have S' := (S.keep hx hy hyx).map hy (fun r h => (mem_keep.mp h).2) inj
  have hy' := nodup_names inj hy fun _ h => h
  have len : (ys.map f).length = 7 := (List.length_map _).trans hl
  have all (i : Fin 7) : i ∈ ys.map f := Decidable.byContradiction fun no => by
    have := length_le_of_nodup (List.nodup_cons.mpr ⟨no, hy'⟩) fun j _ => List.mem_finRange j
    rw [List.length_cons, len, List.length_finRange] at this
    exact absurd this (by decide)
  refine no_seven hy' len all S' (List.mem_map.mpr ⟨[], mem_keep.mpr ⟨ho, nofun⟩, rfl⟩) ?_ (fun r₀ h₀ => ?_)
    (nodup_names inj hd hm) ((List.length_map _).trans h₄) fun r₀ h₀ m₀ hm₀ => ?_
  · rw [List.length_map]; exact Nat.le_trans (List.length_filter_le ..) h₂
  · obtain ⟨r, h, rfl⟩ := List.mem_map.mp h₀
    exact nodup_names inj (hn r (mem_keep.mp h).1) (mem_keep.mp h).2
  · obtain ⟨r, h, rfl⟩ := List.mem_map.mp h₀
    obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm₀
    exact List.mem_map_of_mem (hr r (mem_keep.mp h).1 m hm')

/-- **Two lists that are too many have at most three common fields**, for seven fields or more. They may be equal, and they
may be in the table or not. -/
theorem three_common {ws : List (List α)} {xs p q : List α} (hx : xs.Nodup) (h₇ : 7 ≤ xs.length)
    (S : Surplus ws xs [p, q]) (ho : [] ∈ ws) (hp : p.Nodup) (hq : q.Nodup) (hs : ∀ x ∈ p, x ∈ xs) :
    (p.filter fun x => decide (x ∈ q)).length ≤ 3 := Nat.le_of_not_lt fun h => by
  have sub : ∀ m ∈ (p.filter fun x => decide (x ∈ q)).take 4, m ∈ p ∧ m ∈ q := fun m hm => by
    have := List.mem_filter.mp (List.mem_of_mem_take hm)
    exact ⟨this.1, of_decide_eq_true this.2⟩
  refine no_four hx h₇ S ho (Nat.le_refl 2) (fun r h => ?_)
    (hp.sublist ((List.take_sublist 4 _).trans List.filter_sublist)) (fun m hm => hs m (sub m hm).1)
    (List.length_take_of_le h) fun r h m hm => ?_
  · rcases List.mem_cons.mp h with rfl | h
    · exact hp
    · exact List.mem_singleton.mp h ▸ hq
  · rcases List.mem_cons.mp h with rfl | h
    · exact (sub m hm).1
    · exact List.mem_singleton.mp h ▸ (sub m hm).2

/-- **Seven fields and 1,959 tails**: the two lists of step REP100 have at most three common fields. That such tails exist
isn't known. -/
theorem seven {ws : List (List (Fin 7))} (h : Passes ws (wanted (digits 7)) (digits 7)) (hl : ws.length = 1959) :
    let vs := ws.map (Extra.clean (digits 7))
    ∃ p q : List (Fin 7), Surplus vs (digits 7) [p, q] ∧ (p.filter fun x => decide (x ∈ q)).length ≤ 3 := by
  intro vs
  obtain ⟨p, q, hp, hq, S, _⟩ := REP100Cases.seven h hl
  exact ⟨p, q, S, three_common (List.nodup_finRange 7) (by decide) S (List.mem_map.mpr ⟨[], h.1, rfl⟩) hp hq
    fun x _ => List.mem_finRange x⟩

end

/-! ## What the template leaves open -/

/-- The demands `m :: u` that none of the tails serves. The tails without `m` are one number with a bit for each. -/
def unmet (ms ys : List Nat) (ws : List Word) : List Word := ms.flatMap fun m =>
  let there := Absent.marks 7 (ws.map (without m))
  ((Extra.targets ys m).filter fun u => !Absent.marked 7 there u).map (m :: ·)

/-- **The demands that the 973 tails don't serve**: 3,936 for the four missing fields and 2,952 for the other three. Without
the field `5`, which is all that the proof looks at, 182 of the tails are left, and 864 demands. -/
theorem unmet_sizes : (unmet [1, 2, 3, 4] (Upto 6) (words [] early)).length = 3936 ∧
    (unmet [0, 5, 6] (Upto 6) (words [] early)).length = 2952 ∧ (keep noFive (words [] early)).length = 182 ∧
    (unmet noFive noFive (keep noFive (words [] early))).length = 864 := by decide +kernel

/-! ## Controls -/

/-- A tail as a decimal number: the digit `1` is the field `0`, and `6` is the field `5`. `0` is the empty tail. -/
def spell : Nat → Nat → List (Fin 6) → List (Fin 6)
  | 0, _, w => w
  | k + 1, n, w => if n = 0 then w else spell k (n / 10) (⟨(n % 10 - 1) % 6, Nat.mod_lt _ (by decide)⟩ :: w)

/-- 328 tails for six fields. `scripts/rep112/weights.py` counts them too. -/
def sixTable : List (List (Fin 6)) := List.map (spell 6 · []) [
  0, 12, 13, 14, 15, 16, 23, 24, 25, 26, 43, 53, 54, 56, 63, 64, 321, 341, 342, 345, 346, 351, 352, 361, 362, 365, 421, 451,
  452, 461, 462, 465, 521, 621, 651, 652, 1243, 1324, 1325, 1326, 1354, 1356, 1364, 1423, 1425, 1426, 1453, 1456, 1463, 1523,
  1524, 1526, 1623, 1624, 1625, 1653, 1654, 2134, 2314, 2315, 2316, 2354, 2356, 2364, 2413, 2415, 2416, 2453, 2456, 2463,
  2513, 2514, 2516, 2613, 2614, 2615, 2653, 2654, 4312, 4315, 4316, 4325, 4326, 4356, 5312, 5314, 5316, 5324, 5326, 5364,
  5412, 5413, 5416, 5423, 5426, 5463, 5612, 5613, 5614, 5623, 5624, 6312, 6314, 6315, 6324, 6325, 6354, 6412, 6413, 6415,
  6423, 6425, 6453, 12345, 12346, 12365, 12465, 12634, 14352, 15342, 15362, 15436, 15462, 15634, 16352, 16432, 16435, 16452,
  21436, 21543, 21563, 21564, 24351, 25341, 25361, 25436, 25461, 25634, 26351, 26431, 26435, 26451, 31254, 31256, 31462,
  31465, 32145, 32164, 32165, 32461, 32465, 34126, 34152, 34156, 34251, 34256, 35142, 35162, 35164, 35241, 35261, 35264,
  35461, 35462, 36124, 36152, 36154, 36251, 36254, 36421, 36451, 36452, 41253, 41256, 41362, 41365, 42135, 42163, 42165,
  42361, 42365, 45132, 45162, 45163, 45231, 45261, 45263, 45361, 45362, 46123, 46152, 46153, 46251, 46253, 46321, 46351,
  46352, 51234, 51263, 51264, 51346, 52136, 52143, 52146, 52346, 54321, 56321, 56421, 56431, 56432, 61253, 61254, 61342,
  61345, 62135, 62143, 62145, 62341, 62345, 65132, 65142, 65143, 65231, 65241, 65243, 65341, 65342, 125364, 125463, 132456,
  132654, 134652, 135426, 135624, 142356, 142653, 143625, 145326, 145623, 152643, 162354, 162453, 163425, 165324, 165423,
  213645, 214635, 215346, 231456, 231654, 234651, 235416, 235614, 241356, 241653, 243615, 245316, 245613, 251643, 261354,
  261453, 263415, 265314, 265413, 312645, 315246, 315642, 325146, 325641, 341625, 342615, 345216, 345612, 361425, 362415,
  365214, 365412, 412635, 415236, 415632, 425136, 425631, 431652, 432156, 432651, 435126, 435621, 461325, 462315, 465213,
  465312, 512436, 513642, 514632, 521634, 523641, 524631, 531426, 531624, 532416, 532614, 534621, 541326, 541623, 542316,
  542613, 543612, 561324, 561423, 562314, 562413, 563412, 612435, 615234, 615432, 625134, 625431, 631452, 632154, 632451,
  635124, 635421, 641352, 642153, 642351, 643125, 645123, 645321]

/-- What is counted for a table: `rs` is its surplus. -/
def counts (ws rs : List (List (Fin 6))) : Bool := ws.all (fun w => decide w.Nodup) &&
  (digits 6).all fun m => REP84Supports.uses (ws.map (without m)) (rs.map (without m) ++ Extra.targets (digits 6) m)

theorem counts_iff {ws rs : List (List (Fin 6))} (h : counts ws rs = true) : Surplus ws (digits 6) rs :=
  have ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  ⟨fun w hw => of_decide_eq_true (List.all_eq_true.mp h₁ w hw), fun _ _ x _ => List.mem_finRange x,
    fun m hm => REP84Supports.uses_perm (List.all_eq_true.mp h₂ m hm)⟩

theorem six_counts : counts sixTable [[0, 1, 2, 3], [1, 0, 3, 2]] = true := by decide +kernel

theorem six_absent : (sixTable.contains [] && !sixTable.contains [0, 1, 2, 3] && !sixTable.contains [1, 0, 3, 2]) = true := by
  decide +kernel

/-- **Six fields are too few**: here both lists are absent and have the same four fields. -/
theorem six_fields : Surplus sixTable (digits 6) [[0, 1, 2, 3], [1, 0, 3, 2]] ∧ [] ∈ sixTable ∧
    [0, 1, 2, 3] ∉ sixTable ∧ [1, 0, 3, 2] ∉ sixTable := by
  have h := six_absent
  refine ⟨counts_iff six_counts, ?_⟩
  generalize sixTable = t at h ⊢
  obtain ⟨h, h₃⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  have no {v : List (Fin 6)} (h : (!t.contains v) = true) : v ∉ t := fun hv => by
    rw [List.contains_iff_mem.mpr hv] at h; cases h
  exact ⟨List.contains_iff_mem.mp h₁, no h₂, no h₃⟩

/-- By how much the demands weigh more than the known tails and `n` lists together. -/
def margin (forced : List Word) (ys : List Nat) (y : Nat → Word → Int) (n : Int) : Int :=
  load y ys - total (weigh y ys) (keep ys forced) - n * 2020

/-- A template with `2, 3, 4` in the place of `4, 3, 2`. -/
def spoiled : List Word := (words [] early).map fun w => if w = [4, 3, 2] then [2, 3, 4] else w

/-- **The margin is 202**, and the pruning rule needs that it is positive.
* A corrupted forced tail: it is negative for `spoiled`.
* A reversed template: the weights for `early` don't do for `late`, nor the other way round.
* Three lists too many could balance the weights. So the rule says nothing about them. -/
theorem margins : margin (words [] early) noFive weights 2 = 202 ∧ margin (words [] late) noOne turned 2 = 202 ∧
    [4, 3, 2] ∈ words [] early ∧ margin spoiled noFive weights 2 = -629 ∧
    margin (words [] late) noOne weights 2 = -16617 ∧ margin (words [] early) noFive turned 2 = -16617 ∧
    margin (words [] early) noFive weights 3 = -1818 := by decide +kernel

end Cleap.Tests.REP112

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.total_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.total_append
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.total_perm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.total_perm
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.total_map' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.total_map
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.total_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.total_congr
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.total_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.total_add
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.total_zero' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.total_zero
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.total_swap' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.total_swap
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.total_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.total_le
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.balance' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.balance
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.prune' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.prune
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.without_names' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.without_names
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.nodup_names' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.nodup_names
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.of_names' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.of_names
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.names_inj' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.names_inj
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.map
/-- info: 'Cleap.Tests.REP112.good_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP112.good_iff
/-- info: 'Cleap.Tests.REP112.templates' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP112.templates
/-- info: 'Cleap.Tests.REP112.early_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP112.early_good
/-- info: 'Cleap.Tests.REP112.late_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP112.late_good
/-- info: 'Cleap.Tests.REP112.forced_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP112.forced_only
/-- info: 'Cleap.Tests.REP112.no_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP112.no_table
/-- info: 'Cleap.Tests.REP112.of_words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP112.of_words
/-- info: 'Cleap.Tests.REP112.seven_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP112.seven_of
/-- info: 'Cleap.Tests.REP112.no_seven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP112.no_seven
/-- info: 'Cleap.Tests.REP112.no_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP112.no_four
/-- info: 'Cleap.Tests.REP112.three_common' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP112.three_common
/-- info: 'Cleap.Tests.REP112.seven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP112.seven
/-- info: 'Cleap.Tests.REP112.unmet_sizes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP112.unmet_sizes
/-- info: 'Cleap.Tests.REP112.counts_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP112.counts_iff
/-- info: 'Cleap.Tests.REP112.six_counts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP112.six_counts
/-- info: 'Cleap.Tests.REP112.six_absent' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP112.six_absent
/-- info: 'Cleap.Tests.REP112.six_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP112.six_fields
/-- info: 'Cleap.Tests.REP112.margins' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP112.margins
