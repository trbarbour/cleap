import Cleap.Tests.REP181Four
import Cleap.Tests.REP183Weights

/-!
# Cleap.Tests.REP183Faces: four tight faces need 1,969 tails (step REP183)

doc/TASK-LEAN-AFTER-1508.md; doc/NOTE-LEAN-1508-MASKS.md; results in doc/reports/REPORT-REP183.md. Step REP94: tails for seven fields with four
tight faces contain one of two arrangements of 973 tails, and each is the other one read backwards. `REP183Weights` has weights for the
demands that the early one leaves.

* **`early_least`**: tails with numbers that serve all demands and contain the early arrangement are 1,969 or more. `late_least`: so are those
  with the late one.
* **`four_faces`**: tails for seven fields that pass, with four tight faces, are 1,969 or more, whatever the names of the fields.
* **`three_faces`**: fewer tails have three tight faces at most. `four_vary`: so in a table with 1,961 tails the presence of four fields or more
  varies in the spare words, unless some field is in none of them.
* **`different`**: if the spare words of a table with 1,961 tails have four different masks, there are four global words. This closes the case of
  step REP181 for each of its eight lists of sizes.
* Controls: `wrong_weight`, `wrong_tail`.
-/

namespace Cleap.Tests.REP183

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest Cleap.Trace.Obs.FieldsEnv.Weights
open Cleap.Trace.Obs.FieldsEnv.Four (Nowhere Varies steady parts_spare present_tight)
open Cleap.Trace.Obs.FieldsEnv.FourMasks (Masks Marks)
open Reuse REP163
open Extra (spare)
open Cleap.Tests.REP74 (six)
open Cleap.Tests.REP94 (words early late two_kinds)

set_option Elab.async false
set_option maxRecDepth 100000
attribute [-instance] Fin.instLinearOrderPackage

/-! ## Tails with numbers -/

theorem early_nodup : (words [] early).Nodup :=
  (fresh_nodup (f := Open.place [1957, 326, 65, 16, 5, 2, 1] []) (seen := 0) (by decide +kernel)).1

/-- Tails of different fields that serve all demands. -/
structure Good (V : List (List Nat)) : Prop where
  nodup : ∀ w ∈ V, w.Nodup
  over : ∀ w ∈ V, ∀ x ∈ w, x ∈ fields
  serves : Serves fields V

/-- **With the early arrangement they are 1,969 or more.** -/
theorem early_least {V : List (List Nat)} (G : Good V) (kept : ∀ w ∈ words [] early, w ∈ V) : 1969 ≤ V.length := by
  obtain ⟨loads, all⟩ := walk_sound (Nat.eq_of_beq_eq_true done) fields_nodup (Nat.le_refl 7)
  have h := least (D := cap) G.serves fields_nodup early_nodup kept
    (fun w hw => (loads w (G.nodup w hw) (G.over w hw)).1 (List.not_mem_nil)) all
    fun w hw => (loads w (G.nodup w (kept w hw)) (G.over w (kept w hw))).2 hw
  rw [REP94.sizes.1, show cap = 65535 from rfl] at h
  omega

/-- A tail read backwards, with the fields in the other order. -/
theorem flip_without {m : Nat} {w : List Nat} (hm : m ≤ 6) (hw : ∀ x ∈ w, x ≤ 6) :
    without (6 - m) (REP94.flip w) = REP94.flip (without m w) := by
  unfold REP94.flip without
  rw [List.filter_reverse, List.filter_map]
  refine congrArg (fun l => (List.map _ l).reverse) (List.filter_congr fun x hx => ?_)
  have := hw x hx
  exact congrArg not (decide_eq_decide.mpr ⟨fun e => by replace e : 6 - x = 6 - m := e; omega, fun e => by rw [e]⟩)

theorem flip_flip {w : List Nat} (hw : ∀ x ∈ w, x ≤ 6) : REP94.flip (REP94.flip w) = w := by
  unfold REP94.flip
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  exact (List.map_congr_left fun x hx => (by have := hw x hx; show 6 - (6 - x) = x; omega)).trans (List.map_id' w)

theorem in_fields {x : Nat} : x ∈ fields ↔ x ≤ 6 :=
  (show List.range 7 = fields from rfl) ▸ List.mem_range.trans Nat.lt_succ_iff

theorem mem_flip {w : List Nat} {x : Nat} (hx : x ∈ REP94.flip w) : ∃ y ∈ w, x = 6 - y := by
  obtain ⟨y, hy, e⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
  exact ⟨y, hy, e.symm⟩

theorem flip_nodup {w : List Nat} (hn : w.Nodup) (hw : ∀ x ∈ w, x ≤ 6) : (REP94.flip w).Nodup :=
  (List.reverse_perm _).nodup_iff.mpr (nodup_map hn fun x hx y hy e => by
    have := hw x hx; have := hw y hy; replace e : 6 - x = 6 - y := e; omega)

theorem Good.flip {V : List (List Nat)} (G : Good V) : Good (V.map REP94.flip) where
  nodup w hw := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact flip_nodup (G.nodup v hv) fun x hx => in_fields.mp (G.over v hv x hx)
  over w hw x hx := by
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
    obtain ⟨y, _, rfl⟩ := mem_flip hx
    exact in_fields.mpr (Nat.sub_le ..)
  serves m hm u hu := by
    have hm := in_fields.mp hm
    obtain ⟨hn, hs⟩ := Extra.mem_targets.mp hu
    have hu : ∀ x ∈ u, x ≤ 6 := fun x hx => in_fields.mp (hs x hx).1
    obtain ⟨w, hw, e⟩ := G.serves (6 - m) (in_fields.mpr (Nat.sub_le ..)) (REP94.flip u) (Extra.mem_targets.mpr
      ⟨flip_nodup hn hu, fun x hx => by
        obtain ⟨y, hy, rfl⟩ := mem_flip hx
        have := hu y hy
        have := (hs y hy).2
        exact ⟨in_fields.mpr (Nat.sub_le ..), by omega⟩⟩)
    refine ⟨_, List.mem_map_of_mem hw, ?_⟩
    have := flip_without (Nat.sub_le 6 m) fun x hx => in_fields.mp (G.over w hw x hx)
    rwa [e, flip_flip hu, show 6 - (6 - m) = m by omega] at this

/-- The fields of the early arrangement. -/
theorem early_small : ∀ w ∈ words [] early, ∀ x ∈ w, x ≤ 6 := fun w hw x hx =>
  Nat.le_of_ble_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (by decide +kernel : ((words [] early).all fun w => w.all (Nat.ble · 6)) = true) w hw) x hx)

/-- **With the late arrangement they are 1,969 or more** too. -/
theorem late_least {V : List (List Nat)} (G : Good V) (kept : ∀ w ∈ words [] late, w ∈ V) : 1969 ≤ V.length := by
  have := early_least G.flip fun w hw =>
    List.mem_map.mpr ⟨_, kept _ (REP94.mirror.1 w hw), flip_flip (early_small w hw)⟩
  rwa [List.length_map] at this

/-! ## Any fields -/

section
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs ms : List α}

/-- Tails get numbers, if the numbers have names. -/
theorem good_map {f : α → Nat} {g : Nat → α} (hx : xs.Nodup) (P : Passes ws (wanted xs) xs) (hn : ∀ w ∈ ws, w.Nodup)
    (fg : ∀ x ∈ fields, f (g x) = x) (gf : ∀ y, g (f y) = y) (into : ∀ y, f y ∈ fields) (all : ∀ x, x ∈ xs) : Good (ws.map (List.map f)) where
  nodup w hw := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    exact nodup_map (hn v hv) fun x _ y _ e => (gf x).symm.trans ((congrArg g e).trans (gf y))
  over w hw x hx := by
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hw
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact into y
  serves m hm u hu := by
    obtain ⟨hu, hs⟩ := Extra.mem_targets.mp hu
    have back : (u.map g).map f = u := by
      rw [List.map_map]; exact (List.map_congr_left fun x hx => fg x (hs x hx).1).trans (List.map_id' u)
    have t : u.map g ∈ Extra.targets xs (g m) := Extra.mem_targets.mpr
      ⟨nodup_map hu fun x hx y hy e => (fg x (hs x hx).1).symm.trans ((congrArg f e).trans (fg y (hs y hy).1)), fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact ⟨all _, fun e => (hs y hy).2 ((fg y (hs y hy).1).symm.trans ((congrArg f e).trans (fg m hm)))⟩⟩
    obtain ⟨w, hw, e⟩ := List.mem_map.mp (P.onto hx (all (g m)) _ t)
    refine ⟨_, List.mem_map_of_mem hw, ?_⟩
    rw [← back, ← e]
    unfold without
    rw [List.filter_map]
    exact congrArg _ (List.filter_congr fun x _ => congrArg not (decide_eq_decide.mpr
      ⟨fun h => (gf x).symm.trans (congrArg g h), fun h => h ▸ fg m hm⟩))

/-- **With one of the two arrangements they are 1,969 or more**, whatever the names `g` of the fields. -/
theorem kind_least (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (P : Passes ws (wanted xs) xs) (hn : ∀ w ∈ ws, w.Nodup)
    {g : Nat → α} (inj : ∀ x ≤ 6, ∀ y ≤ 6, g x = g y → x = y) {k : Absent.Kind} (hk : k ∈ [early, late])
    (tails : ∀ b ∈ k, ∀ i, (Absent.Kind.word six 6 b.1 b.2 i).map g ∈ ws) : 1969 ≤ ws.length := by
  -- the numbers of the fields
  have onto : ∀ y, ∃ x ∈ fields, g x = y := fun y => by
    have n : (fields.map g).Nodup := nodup_map fields_nodup fun x hx y hy => inj x (in_fields.mp hx) y (in_fields.mp hy)
    have := (same_fields n (fun x _ => all x) (by rw [h₇, List.length_map]; decide) y).mp (all y)
    exact List.mem_map.mp this
  let f (y : α) : Nat := ((fields.find? fun x => decide (g x = y)).getD 0)
  have f_spec (y : α) : f y ∈ fields ∧ g (f y) = y := by
    show ((fields.find? fun x => decide (g x = y)).getD 0) ∈ fields ∧ g ((fields.find? fun x => decide (g x = y)).getD 0) = y
    match e : fields.find? fun x => decide (g x = y) with
    | none =>
      obtain ⟨x, hx, h⟩ := onto y
      exact absurd (decide_eq_true h) (List.find?_eq_none.mp e x hx)
    | some x =>
      have s := List.find?_some e
      exact ⟨List.mem_of_find?_eq_some e, of_decide_eq_true s⟩
  have fg : ∀ x ∈ fields, f (g x) = x := fun x hx => inj _ (in_fields.mp (f_spec _).1) _ (in_fields.mp hx) (f_spec _).2
  have G := good_map hx P hn fg (fun y => (f_spec y).2) (fun y => (f_spec y).1) all
  have there (hs : ∀ w ∈ words [] k, ∀ x ∈ w, x ≤ 6) : ∀ w ∈ words [] k, w ∈ ws.map (List.map f) := fun w hw => by
    have : ∀ {seen : List Nat} {k' : Absent.Kind}, w ∈ words seen k' → ∃ b ∈ k', ∃ i, Absent.Kind.word six 6 b.1 b.2 i = w := by
      intro seen k'
      induction k' generalizing seen with
      | nil => exact nofun
      | cons b k' ih =>
        intro hw
        rcases List.mem_append.mp hw with h | h
        · obtain ⟨i, _, e⟩ := List.mem_map.mp (List.mem_filter.mp h).1
          exact ⟨b, List.mem_cons_self, i, e⟩
        · obtain ⟨b, hb, h⟩ := ih h
          exact ⟨b, List.mem_cons_of_mem _ hb, h⟩
    obtain ⟨b, hb, i, e⟩ := this hw
    refine List.mem_map.mpr ⟨_, tails b hb i, ?_⟩
    rw [e, List.map_map]
    exact (List.map_congr_left fun x hx => fg x (in_fields.mpr (hs w hw x hx))).trans (List.map_id' w)
  rw [← List.length_map (f := List.map f) (as := ws)]
  rcases List.mem_cons.mp hk with rfl | hk
  · exact early_least G (there early_small)
  · cases List.mem_singleton.mp hk
    refine late_least G (there fun w hw x hx => ?_)
    have := early_small _ (REP94.mirror.2 w hw) (6 - x) (List.mem_reverse.mpr (List.mem_map_of_mem (f := (6 - ·)) hx))
    exact Nat.le_of_ble_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
      (by decide +kernel : ((words [] late).all fun w => w.all (Nat.ble · 6)) = true) w hw) x hx)

/-- **Four tight faces need 1,969 tails.** -/
theorem four_faces (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (P : Passes ws (wanted xs) xs) (hn : ∀ w ∈ ws, w.Nodup)
    (hd : ms.Nodup) (h₄ : ms.length = 4) (h : ∀ m ∈ ms, Tight (keep (without m xs) ws) (without m xs)) : 1969 ≤ ws.length :=
  have ⟨_, inj, _, hk, _, tails⟩ := two_kinds hx h₇ all hd h₄ h
  kind_least hx h₇ all P hn inj hk tails

/-- **Fewer than 1,969 tails have three tight faces at most.** -/
theorem three_faces (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (P : Passes ws (wanted xs) xs) (hn : ∀ w ∈ ws, w.Nodup)
    (few : ws.length < 1969) (hd : ms.Nodup) (h : ∀ m ∈ ms, Tight (keep (without m xs) ws) (without m xs)) : ms.length ≤ 3 := by
  match ms, hd, h with
  | [], _, _ | [_], _, _ | [_, _], _, _ | [_, _, _], _, _ => simp only [List.length_cons, List.length_nil]; omega
  | a :: b :: c :: d :: l, hd, h =>
    exact absurd (four_faces hx h₇ all P hn (hd.sublist (List.sublist_append_left [a, b, c, d] l)) rfl
      fun m hm => h m (List.mem_append_left l hm)) (Nat.not_le_of_lt few)

theorem size (h₇ : xs.length = 7) (W : More 4 ws xs) : ws.length = 1961 := by rw [W.size, h₇, REP62Six.low_seven]

/-- **At least four presences vary**, if each field is in some spare word. Step REP169 had three. -/
theorem four_vary (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (W : More 4 ws xs)
    (some : ∀ x ∈ xs, ¬ Nowhere (spare ws xs) xs x) : 4 ≤ (xs.filter fun x => decide (Varies (spare ws xs) xs x)).length := by
  have P := parts_spare W hx (by omega)
  have sum := FieldsEnv.split_length (fun x => decide (Varies (spare ws xs) xs x)) xs
  have := three_faces hx h₇ all W.passes W.nodup (by rw [size h₇ W]; decide) (hx.sublist List.filter_sublist)
    (ms := xs.filter fun x => !decide (Varies (spare ws xs) xs x)) fun x hm => by
      obtain ⟨hm, no⟩ := List.mem_filter.mp hm
      have no := of_decide_eq_false (Bool.not_eq_true' .. |>.mp no)
      exact present_tight W hx (by omega) hm ((steady P no).resolve_left (some x hm))
  omega

/-- **Four different masks give four global words**, for an actual table. Nothing of step REP181's case is left. -/
theorem different {ms : List (List α)} (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (W : More 4 ws xs)
    (M : Masks (spare ws xs) xs ms) (hd : ms.Nodup) (K : ∀ q, ∃ rs, Marks (spare ws xs) xs ms q rs) : ∃ rs, Glues (spare ws xs) xs rs := by
  rcases REP181.arranged hx h₇ all W M hd K with G | B
  · exact G
  · obtain ⟨_, inj, _, hk, tails, _⟩ := B.placed
    have := kind_least hx h₇ all W.passes W.nodup inj hk tails
    rw [size h₇ W] at this
    exact absurd this (by decide)

end

/-! ## Controls -/

/-- **One weight too large is refused.** The tail `01234` carries 65,532 of at most 65,535. With four more on one of its demands it carries
too much. -/
theorem wrong_weight : weights.getD 5 0 = 1438 ∧
    Nat.beq (walk cap 7 [] (start (trie (weights.set 5 1442)) fields) [] (words [] early)) 0 = true := by decide +kernel

/-- **A tail that isn't in the arrangement is refused** as one that carries nothing. -/
theorem wrong_tail : [0, 1, 2, 3, 4] ∉ words [] early ∧
    Nat.beq (walk cap 7 [] (start (trie weights) fields) [] [[0, 1, 2, 3, 4]]) 0 = true := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP183.done' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP183.done
/-- info: 'Cleap.Tests.REP183.early_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP183.early_nodup
/-- info: 'Cleap.Tests.REP183.early_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP183.early_least
/-- info: 'Cleap.Tests.REP183.flip_without' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP183.flip_without
/-- info: 'Cleap.Tests.REP183.flip_flip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP183.flip_flip
/-- info: 'Cleap.Tests.REP183.in_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP183.in_fields
/-- info: 'Cleap.Tests.REP183.mem_flip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP183.mem_flip
/-- info: 'Cleap.Tests.REP183.flip_nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP183.flip_nodup
/-- info: 'Cleap.Tests.REP183.Good.flip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP183.Good.flip
/-- info: 'Cleap.Tests.REP183.early_small' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP183.early_small
/-- info: 'Cleap.Tests.REP183.late_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP183.late_least
/-- info: 'Cleap.Tests.REP183.good_map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP183.good_map
/-- info: 'Cleap.Tests.REP183.kind_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP183.kind_least
/-- info: 'Cleap.Tests.REP183.four_faces' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP183.four_faces
/-- info: 'Cleap.Tests.REP183.three_faces' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP183.three_faces
/-- info: 'Cleap.Tests.REP183.size' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP183.size
/-- info: 'Cleap.Tests.REP183.four_vary' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP183.four_vary
/-- info: 'Cleap.Tests.REP183.different' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP183.different
/-- info: 'Cleap.Tests.REP183.wrong_weight' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP183.wrong_weight
/-- info: 'Cleap.Tests.REP183.wrong_tail' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP183.wrong_tail

end Cleap.Tests.REP183
