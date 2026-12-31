import Cleap.Tests.REP180Seven
import Cleap.Tests.REP182Three
import Cleap.Tests.REP183Faces
import Cleap.Tests.REP184Seven
import Cleap.Tests.REP186Four

/-!
# Cleap.Tests.REP186AJoin: only four absent lists are left of a table with 1,961 tails (step REP186A)

doc/TASK-LEAN-AFTER-1508.md; results in doc/reports/REPORT-REP186A.md. Steps REP180 to REP186 joined, for seven fields.

* **`one_pair`**: two presences that are cut differently need three different masks. So of four masks at most two are equal.
* **`no_broken`**: four words give the spare ones. All masks are different (step REP183), or two are equal (steps REP182 and REP184).
* **`remains`**: so the spare words are those of four absent lists, with a pattern of `patterns`. No table is known to have one.
* **`exact`**: seven fields need 6,401 orders exactly if there is no such table. Nothing here says that there is none.
* Controls: `both_occur`: views alone exclude neither kind of masks. `all_equal`: `one_pair` needs its premise.
-/

namespace Cleap.Tests.REP186A

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest Cleap.Trace.Obs.FieldsEnv.Rest.Lists
open Cleap.Trace.Obs.Coins.Any.Chain (Order Decides)
open Cleap.Trace.Obs.FieldsEnv.Masks (Masks Marks mask mem_mask)
open Minority (Sees says)
open Extra (clean spare)
open Cleap.Tests.REP169 (Left)

set_option maxRecDepth 100000

section
variable {α : Type} [DecidableEq α] {ws ms : List (List α)} {xs : List α} {P : α → List (List α)}

/-! ## The wording of the steps is the same -/

theorem masks₁ (M : Masks P xs ms) : FourMasks.Masks P xs ms := ⟨M.four, M.own, M.shows⟩
theorem masks₂ (M : Masks P xs ms) : Double.Masks P xs ms := ⟨M.four, M.own, M.shows⟩
theorem masks₄ (M : Masks P xs ms) : REP184.Masks P xs ms := ⟨M.four, M.own, M.shows⟩
theorem marks₁ {q : α × α} {rs : List (List α × Bool)} (K : Marks P xs ms q rs) : FourMasks.Marks P xs ms q rs := ⟨K.slots, K.shows⟩
theorem marks₂ {q : α × α} {rs : List (List α × Bool)} (K : Marks P xs ms q rs) : Double.Marks P xs ms q rs := ⟨K.slots, K.shows⟩

/-! ## How many masks can be equal -/

/-- **Two masks don't cut two presences differently.** -/
theorem two_values (M : Masks P xs ms) {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) (D : Anchors.Two P xs x y) (u v : List α) :
    ¬ ∀ d ∈ ms, d = u ∨ d = v := fun h => by
  obtain ⟨m, hm, mx, my, ⟨a, ha, b, hb, l⟩, ⟨c, hc, d, hd, r⟩, ⟨e, he, n⟩, ⟨f, hf, s⟩⟩ := D
  have key : ∀ w ∈ P m, (says (x, x) w = decide (x ∈ u) ∧ says (y, y) w = decide (y ∈ u)) ∨
      (says (x, x) w = decide (x ∈ v) ∧ says (y, y) w = decide (y ∈ v)) := fun w hw => by
    obtain ⟨d, hd, e⟩ := List.mem_map.mp ((M.shows m hm).mem_iff.mp (List.mem_map_of_mem hw))
    have t {z : α} (hz : z ∈ xs) (ne : m ≠ z) : says (z, z) w = decide (z ∈ d) := by
      rw [REP175A.says_there]
      exact decide_eq_decide.mpr ⟨fun a => (mem_without.mp (e ▸ mem_mask.mpr ⟨hz, a⟩ : z ∈ without m d)).1,
        fun a => (mem_mask.mp (e ▸ mem_without.mpr ⟨a, ne.symm⟩ : z ∈ mask xs w)).2⟩
    rcases h d hd with rfl | rfl
    · exact .inl ⟨t hx mx.1, t hy my.1⟩
    · exact .inr ⟨t hx mx.1, t hy my.1⟩
  have ka := key a ha; have kb := key b hb; have kc := key c hc; have kd := key d hd; have ke := key e he; have kf := key f hf
  revert l r n s ka kb kc kd ke kf
  generalize says (x, x) a = a₁, says (y, y) a = a₂, says (x, x) b = b₁, says (y, y) b = b₂, says (x, x) c = c₁, says (y, y) c = c₂,
    says (x, x) d = d₁, says (y, y) d = d₂, says (x, x) e = e₁, says (y, y) e = e₂, says (x, x) f = f₁, says (y, y) f = f₂,
    decide (x ∈ u) = p, decide (y ∈ u) = q, decide (x ∈ v) = p', decide (y ∈ v) = q'
  intro l r n s ka kb kc kd ke kf
  have pp : p ≠ p' := fun e => l (by rcases ka with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases kb with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp only [e])
  have qq : q ≠ q' := fun e => r (by rcases kc with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rcases kd with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [e])
  have nn : p ≠ q ∨ p' ≠ q' := ke.imp (fun ⟨a, b⟩ => a ▸ b ▸ n) fun ⟨a, b⟩ => a ▸ b ▸ n
  have ss : p = q ∨ p' = q' := kf.imp (fun ⟨a, b⟩ => a ▸ b ▸ s) fun ⟨a, b⟩ => a ▸ b ▸ s
  clear ka kb kc kd ke kf l r n s
  revert p q p' q'; decide

/-- **Four masks are all different, or just two of them are equal**, if two presences are cut differently. -/
theorem one_pair (M : Masks P xs ms) {x y : α} (hx : x ∈ xs) (hy : y ∈ xs) (T : Anchors.Two P xs x y) (hd : ¬ ms.Nodup) :
    ∃ D S T, ms.Perm [D, D, S, T] ∧ D ≠ S ∧ D ≠ T ∧ S ≠ T := by
  have F := two_values M hx hy T
  -- a mask that comes twice, in front
  have pair : ∃ D S T, ms.Perm [D, D, S, T] := by
    match ms, M.four with
    | [a, b, c, d], _ =>
      by_cases e₁ : a = b
      · exact ⟨a, c, d, e₁ ▸ .refl _⟩
      by_cases e₂ : a = c
      · exact ⟨a, b, d, e₂ ▸ .cons _ (.swap ..)⟩
      by_cases e₃ : a = d
      · exact ⟨a, b, c, e₃ ▸ .cons _ (List.perm_append_comm (l₁ := [b, c]) (l₂ := [a]))⟩
      by_cases e₄ : b = c
      · exact ⟨b, a, d, e₄ ▸ List.Perm.append_right [d] (List.perm_append_comm (l₁ := [a]) (l₂ := [b, b]))⟩
      by_cases e₅ : b = d
      · exact ⟨b, a, c, e₅ ▸ (List.Perm.swap ..).trans (.cons _ (List.perm_append_comm (l₁ := [a, c]) (l₂ := [b])))⟩
      by_cases e₆ : c = d
      · exact ⟨c, a, b, e₆ ▸ List.perm_append_comm (l₁ := [a, b]) (l₂ := [c, c])⟩
      refine (hd ?_).elim
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨nofun, .nil⟩⟩⟩⟩
      · exact fun h => by
          rcases List.mem_cons.mp h with h | h
          · exact e₁ h
          rcases List.mem_cons.mp h with h | h
          · exact e₂ h
          exact e₃ (List.mem_singleton.mp h)
      · exact fun h => (List.mem_cons.mp h).elim e₄ fun h => e₅ (List.mem_singleton.mp h)
      · exact fun h => e₆ (List.mem_singleton.mp h)
  obtain ⟨D, S, T, p⟩ := pair
  have G (u v : List α) (h : ∀ d ∈ [D, D, S, T], d = u ∨ d = v) : False := F u v fun d hd => h d (p.mem_iff.mp hd)
  refine ⟨D, S, T, p, fun e => G D T ?_, fun e => G D S ?_, fun e => G D S ?_⟩ <;>
    exact List.forall_mem_cons.mpr ⟨.inl rfl, List.forall_mem_cons.mpr ⟨.inl rfl, List.forall_mem_cons.mpr
      ⟨by first | exact .inr rfl | exact .inl e.symm, List.forall_mem_singleton.mpr
        (by first | exact .inr rfl | exact .inl e.symm | exact .inr e.symm)⟩⟩⟩

/-! ## No table without four words -/

theorem few (h₇ : xs.length = 7) (W : More 4 ws xs) : ws.length < 1969 := by rw [REP183.size h₇ W]; decide

/-- **Four words give the spare ones.** Step REP175A's third case doesn't occur in a table. -/
theorem no_broken (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (L : Left ws xs) : ¬ REP175A.Broken (spare ws xs) xs :=
  fun B => by
  obtain ⟨ms, M, K, _⟩ := REP180.of_table hx h₇ L
  by_cases hd : ms.Nodup
  · exact B.none (REP183.different hx h₇ all L.more (masks₁ M) hd fun q => (K q).imp fun _ => marks₁)
  obtain ⟨x, hx', y, hy, ⟨_, _, two⟩, _⟩ := B.why
  obtain ⟨D, S, T, o, DS, DT, ST⟩ := one_pair M hx' hy two hd
  have no : ¬ ∃ rows, Four.Shows (spare ws xs) xs rows := fun ⟨_, h⟩ =>
    B.none ⟨_, FromRows.rows_glue (REP175A.fromRows L.parts) h hx (h₇ ▸ by decide)⟩
  obtain ⟨g, s, _⟩ := REP182.of_table hx h₇ all L.more (masks₂ M) (fun q => (K q).imp fun _ => marks₂) o DS DT ST no
  have none (W : List α) : ¬ REP184.Shape xs g ms W := REP184.tables hx h₇ all L.more
    (fun _ d t => REP183.three_faces hx h₇ all L.more.passes L.more.nodup (few h₇ L.more) d t) (masks₄ M)
  rcases s with s | s
  · exact none T ⟨D, S, o, s.full⟩
  · exact none S ⟨D, T, o.trans (.cons _ (.cons _ (.swap ..))), s.full⟩

/-! ## What is left -/

/-- **The patterns that are left**: those of step REP186 with at most three fields in all four lists. -/
def patterns : List (List (List Bool)) := REP186.patterns.filter (zero 3)

/-- **At most three fields are in all four lists**, since their faces are tight. -/
theorem three_common {rs : List (List α)} (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (W : More 4 ws xs) (E : Extras ws xs rs) :
    (xs.filter fun x => (Rest.left x rs).isEmpty).length ≤ 3 :=
  REP183.three_faces hx h₇ all W.passes W.nodup (few h₇ W) (hx.sublist List.filter_sublist) fun x hm => by
    have F := E.surplus.face hx (REP175.over E) x
    rw [List.isEmpty_iff.mp (List.mem_filter.mp hm).2] at F
    exact (tight_iff_none (hx.sublist List.filter_sublist) (show 2 ≤ (without x xs).length by
      have := REP141.face_length hx all x; omega)).mpr ⟨F, mem_keep.mpr ⟨E.empty, nofun⟩⟩

/-- **The one case that is left**: four words give the spare ones, none of them is a tail, and their pattern is one of `patterns`. -/
structure Absent (ws : List (List α)) (xs : List α) (rs : List (List α)) : Prop where
  four : rs.length = 4
  glued : Glues (spare ws xs) xs rs
  extras : Extras ws xs rs
  none : ∀ a ∈ rs, a ∉ ws
  pattern : ∃ ys : List α, ys.Perm xs ∧ pattern ys rs ∈ patterns

/-- **What is left of a table with 1,961 tails for seven fields.** -/
theorem remains (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (L : Left ws xs) : ∃ rs, Absent ws xs rs := by
  rcases REP175A.remains hx h₇ all L with ⟨rs, h₄, G, E, no, ys, e, h⟩ | ⟨ss, h₃, _, E, _, p, _⟩ | ⟨_, B⟩
  · refine ⟨rs, h₄, G, E, no, ys, e, List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨h, ?_⟩, ?_⟩⟩
    · have t := REP186.two_crowded E (fun h => no _ h E.empty) h₄ hx h₇ all
      rw [← (e.filter _).length_eq] at t
      have c : ys.filter (REP186.crowded ∘ Rest.Lists.mask rs) = ys.filter fun x => Nat.ble 2 (Rest.left x rs).length :=
        List.filter_congr fun x _ => REP186.crowded_mask
      unfold Rest.Lists.pattern
      rw [List.filter_map, List.length_map, c]
      exact Nat.ble_eq.mpr t
    · have t := three_common hx h₇ all L.more E
      rw [← (e.filter _).length_eq] at t
      unfold zero Rest.Lists.pattern
      rw [Nat.ble_eq, List.filter_map, List.length_map, show ys.filter ((·.all id) ∘ Rest.Lists.mask rs) = _ from
        List.filter_congr fun x _ => (left_empty x rs).symm]
      exact t
  · exact (REP185A.none_left E hx h₇ h₃ all (REP185.left E hx h₇ h₃ p)).elim
  · exact (no_broken hx h₇ all L B).elim

/-- **For any 1,961 tails that pass**, without another premise. -/
theorem tails (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (h : Passes ws (wanted xs) xs) (hl : ws.length = 1961) :
    ∃ rs, Absent (ws.map (clean xs)) xs rs := remains hx h₇ all (REP169.left hx h₇ all h hl)

end

/-- **How many patterns are left**: evaluated, and not a theorem, as in step REP175A. No theorem uses the number. -/
def countLeft : Nat := patterns.length

#guard countLeft = 16514

/-- **Exactly what is missing.** Seven fields need 6,401 orders if and only if no table has four such absent lists. -/
theorem exact {c : Ty} (h : (Leaf.all c).length = 7) :
    (∀ F : List (Order c), Decides F → 6401 ≤ F.length) ↔ ∀ ws rs, Left ws (digits 7) → ¬ Absent ws (digits 7) rs :=
  (REP169.exact h).trans ⟨fun no ws _ L => (no ws L).elim, fun no ws L =>
    have ⟨rs, A⟩ := remains (List.nodup_finRange 7) List.length_finRange List.mem_finRange L
    no ws rs L A⟩

/-! ## Controls -/

attribute [-instance] Fin.instLinearOrderPackage

open REP171 (all five lone left)

/-- **Views alone exclude neither case**: step REP171's `five` has four different masks, and `lone` has two equal ones. No four words give
these views, so it matters in both cases that the words are the spare ones of a table. -/
theorem both_occur : (Masks five all REP180.fiveMasks ∧ REP180.fiveMasks.Nodup) ∧ Masks lone all [all, all, [1, 2, 3, 4, 5, 6], []] :=
  ⟨⟨REP180.five_masks.1, REP180.five_masks.2.1⟩, REP180.lone_masks⟩

/-- **`one_pair` needs its presences.** Four words with all fields have four equal masks, and no two presences are cut differently. -/
theorem all_equal : Masks (left REP180.orders) all (List.replicate 4 all) ∧
    ¬ ∃ D S T, (List.replicate 4 all).Perm [D, D, S, T] ∧ D ≠ S ∧ D ≠ T ∧ S ≠ T :=
  ⟨REP180.constant.1, fun ⟨_, _, _, p, h, _⟩ => h ((List.eq_of_mem_replicate (p.mem_iff.mpr (.head _))).trans
    (List.eq_of_mem_replicate (p.mem_iff.mpr (.tail _ (.tail _ (.head _))))).symm)⟩

end Cleap.Tests.REP186A

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP186A.masks₁' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186A.masks₁
/-- info: 'Cleap.Tests.REP186A.masks₂' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186A.masks₂
/-- info: 'Cleap.Tests.REP186A.masks₄' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186A.masks₄
/-- info: 'Cleap.Tests.REP186A.marks₁' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186A.marks₁
/-- info: 'Cleap.Tests.REP186A.marks₂' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186A.marks₂
/-- info: 'Cleap.Tests.REP186A.two_values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186A.two_values
/-- info: 'Cleap.Tests.REP186A.one_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186A.one_pair
/-- info: 'Cleap.Tests.REP186A.few' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186A.few
/-- info: 'Cleap.Tests.REP186A.no_broken' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186A.no_broken
/-- info: 'Cleap.Tests.REP186A.three_common' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186A.three_common
/-- info: 'Cleap.Tests.REP186A.remains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186A.remains
/-- info: 'Cleap.Tests.REP186A.tails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186A.tails
/-- info: 'Cleap.Tests.REP186A.exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186A.exact
/-- info: 'Cleap.Tests.REP186A.both_occur' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186A.both_occur
/-- info: 'Cleap.Tests.REP186A.all_equal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186A.all_equal
