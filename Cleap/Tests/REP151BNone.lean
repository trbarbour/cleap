import Cleap.Tests.REP138BGlued
import Cleap.Tests.REP149Six
import Cleap.Tests.REP151BPart3
import Cleap.Tests.REP151Seven

/-!
# Cleap.Tests.REP151BNone: no table for seven fields lacks three lists (step REP151B)

doc/trace/REP151B.md; results in doc/reports/REPORT-REP151B.md.

* `all_ended`: the parts together. Each of the 3,288 ways has all words of a lesson.
* **`no_long`**: so no table for seven fields lacks three lists of four fields or more. **`none`**: with step REP151, none lacks three lists.
* **`kinds`**, **`next_bound`**: with step REP149 two shapes are left before 6,400 orders. One extra list is empty, and the two others have
  the same three fields, or five fields each with three in common.
* Controls. `five`: a table for five fields can lack three such lists. `lost`: searches with a mistake are refused. `wrong`: a way that has
  the words of no lesson doesn't end. `counts`.
-/

namespace Cleap.Tests.REP151B

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest Reuse Seven
open Cleap.Trace.Obs.Coins.Any.Chain (Order Decides)
open Absent (Word)
open REP150 (S₆)

set_option Elab.async false
set_option maxRecDepth 100000

/-- **Each way has all words of a lesson.** -/
theorem all_ended : ∀ B ∈ begun, ∀ W ∈ after others₄ B, ∃ h, ended (Tree.build 10 sixes) (Tree.build 5 sevens) W h = true := by
  intro B hB W hW
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hB
  have go {i n h : Nat} (c : covered i n h = true) (h₁ : i ≤ k) (h₂ : k < i + n) :
      ∃ h, ended (Tree.build 10 sixes) (Tree.build 5 sevens) W h = true := by
    refine covers_ended c W (List.mem_flatMap.mpr ⟨begun[k], List.mem_iff_getElem?.mpr ⟨k - i, ?_⟩, hW⟩)
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop, Nat.add_sub_cancel' h₁, List.getElem?_eq_getElem hk]
  by_cases h0 : k < 70
  · exact go part₀ (by omega) (by omega)
  by_cases h1 : k < 220
  · exact go part₁ (by omega) (by omega)
  by_cases h2 : k < 480
  · exact go part₂ (by omega) (by omega)
  by_cases h3 : k < 600
  · exact go part₃ (by omega) (by omega)
  by_cases h4 : k < 760
  · exact go part₄ (by omega) (by omega)
  by_cases h5 : k < 900
  · exact go part₅ (by omega) (by omega)
  by_cases h6 : k < 960
  · exact go part₆ (by omega) (by omega)
  refine covers_ended part₇ W (List.mem_flatMap.mpr ⟨begun[k], List.mem_iff_getElem?.mpr ⟨k - 960, ?_⟩, hW⟩)
  rw [List.getElem?_drop, Nat.add_sub_cancel' (by omega), List.getElem?_eq_getElem hk]

/-- The order of the lists doesn't matter. -/
theorem named_perm {ws : List Word} {p q r p' q' r' : Word} (N : Named ws p q r) (e : [p, q, r].Perm [p', q', r']) : Named ws p' q' r' :=
  ⟨N.table.perm e, N.pairs, fun s hs => N.long s (e.mem_iff.mpr hs)⟩

/-- So one can take them in order. -/
theorem ordered {ws : List Word} {p q r : Word} (N : Named ws p q r) (l : List Nat) : ∃ p q r, Named ws p q r ∧ Ordered p q r l := by
  have swap {p q r : Word} (N : Named ws p q r) : Named ws q p r := named_perm N (.swap ..)
  have last {p q r : Word} (N : Named ws p q r) : Named ws p r q := named_perm N ((List.Perm.swap ..).cons _)
  rcases Nat.le_total (value q l) (value p l) with a | a <;> rcases Nat.le_total (value r l) (value q l) with b | b <;>
    rcases Nat.le_total (value r l) (value p l) with c | c
  · exact ⟨_, _, _, N, a, b⟩
  · exact ⟨_, _, _, N, a, b⟩
  · exact ⟨_, _, _, last N, c, b⟩
  · exact ⟨_, _, _, swap (last N), c, a⟩
  · exact ⟨_, _, _, swap N, a, c⟩
  · exact ⟨_, _, _, last (swap N), b, c⟩
  · exact ⟨_, _, _, swap (last (swap N)), b, a⟩
  · exact ⟨_, _, _, swap (last (swap N)), b, a⟩

/-- **No such table has names along the pairs.** -/
theorem not_named {ws : List Word} {p q r : Word} (N : Named ws p q r) : False := by
  obtain ⟨p, q, r, N, order⟩ := ordered N turns
  obtain ⟨B, hB, R⟩ := after_real N (later := [1, 5, 2, 4]) (now := [0, 6, 3]) (done := []) (by decide) (by decide)
    order.tail.tail.tail.tail nothing_real
  obtain ⟨W, hW, R⟩ := after_real N (later := []) (now := [1, 5, 2, 4]) (done := [3, 6, 0]) (by decide) (by decide) order R
  obtain ⟨h, e⟩ := all_ended B hB W hW
  exact ended_false N R e

section
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q r : List α}

/-- **No table for seven fields lacks three lists of four fields or more.** Two of them can be the same. -/
theorem no_long (h : Absent₃ ws xs p q r) (hx : xs.Nodup) (h₇ : xs.length = 7) : ¬ ∀ s ∈ [p, q, r], 4 ≤ s.length := fun h₄ =>
  have ⟨_, _, _, _, N⟩ := seven_of h hx h₇ h₄
  not_named N

/-- **No table for seven fields lacks three lists.** -/
theorem none (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) : ¬ Absent₃ ws xs p q r := fun h =>
  no_long h hx h₇ (REP151.no_three h hx h₇ all)

/-- **Of the two kinds of step REP140 only the one with the empty list is left.** -/
theorem kind_empty (h : Kind ws xs p q r) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) : r = [] ∧ With₀ ws xs p q := by
  cases h.present with
  | all absent =>
    exact (none hx h₇ all ⟨h.surplus, h.empty, h.distinct, List.forall_mem_cons.mpr ⟨h.ha, List.forall_mem_cons.mpr ⟨h.hb,
      List.forall_mem_cons.mpr ⟨h.hc, List.forall_mem_nil _⟩⟩⟩, List.forall_mem_cons.mpr ⟨h.absent.1, List.forall_mem_cons.mpr
        ⟨h.absent.2, List.forall_mem_cons.mpr ⟨absent, List.forall_mem_nil _⟩⟩⟩⟩).elim
  | one empty =>
    subst empty
    exact ⟨rfl, h.surplus, h.distinct, List.forall_mem_cons.mpr ⟨h.ha, List.forall_mem_cons.mpr ⟨h.hb, List.forall_mem_nil _⟩⟩, h.absent⟩

/-- The two shapes that are left for two absent lists beside the empty one. -/
def Left (p q : List α) : Prop :=
  (p.length = 3 ∧ q.length = 3 ∧ ∀ x, x ∈ p ↔ x ∈ q) ∨ (p.length = 5 ∧ q.length = 5 ∧ (common p q).length = 3)

/-- **What is left of the kinds of step REP140**, with step REP149. -/
theorem kinds (h : Kind ws xs p q r) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) : r = [] ∧ With₀ ws xs p q ∧ Left p q :=
  have ⟨e, w⟩ := kind_empty h hx h₇ all
  ⟨e, w, REP149.seven w hx h₇⟩

end

/-- **What 6,400 orders need now**: that no table for the fields `0` to `6` has the empty list as an extra one and lacks two others of
these two shapes. -/
theorem next_bound {c : Ty} {F : List (Order c)} (h : (Leaf.all c).length = 7) (no : ∀ ws p q, With₀ ws (digits 7) p q → ¬ Left p q)
    (hd : Decides F) : 6400 ≤ F.length :=
  REP138B.next_bound h (fun ws p q _ k =>
    have ⟨_, w, l⟩ := kinds k (List.nodup_finRange 7) List.length_finRange List.mem_finRange
    no ws p q w l) hd

/-! ## Controls -/

/-- A table for five fields that lacks `1240`, `10243` and `40123`. -/
def five : Nat :=
  0x1000010000a000000040000010100000080004000408000002000020001000000000000000000000008000000005000000008000004080000000402040004000000800008000000000000000000000000000000008001400000080000800050000004000800002800000000020002000000000000000000000000000002000500000020000000214000002040000020400000100000000880000000000000000000000000000800120000000400040101000000c00000000080000020000200015

/-- **Five fields are too few**: such a table can lack three lists of four fields or more. -/
theorem possible : REP150.lacksAll five 5 [[1, 2, 4, 0], [1, 0, 2, 4, 3], [4, 0, 1, 2, 3]] = true := by decide +kernel

/-- **Mistakes are refused**: a search without its last step, and a search without the words. -/
theorem lost : ((six.take 6).all fun x => (x.2.take 1).all fun y => right S₆ 11 (x.1.map (candidates S₆)) [y] &&
    !right S₆ 11 (x.1.map (candidates S₆)) [(y.1, y.2.dropLast)] && !right S₆ 11 (x.1.map (candidates S₆)) [([], y.2)]) = true := by decide +kernel

/-- **A way about which too little is known doesn't end**, whatever the hint. -/
theorem wrong : ((List.range 8).all fun h => !ended (Tree.build 10 sixes) (Tree.build 5 sevens) nothing h) = true := by decide +kernel

/-- How many lessons and hints there are. -/
theorem counts : (sixes.length, sevens.length, hints.length) = (636, 20, 3288) := by decide +kernel

end Cleap.Tests.REP151B

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.off_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.off_bit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.land_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.land_one
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.serving_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.serving_cons
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.offs_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.offs_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.hits_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.hits_cons
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.hit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.hit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.serving_hits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.serving_hits
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.part_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.part_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.need_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.need_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.quota' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.quota
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.clash_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.clash_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.left_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.left_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.Holds.add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.Holds.add
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.start
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.branch_old' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.branch_old
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.rest_old' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.rest_old
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.branch_new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.branch_new
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.another' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.another
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.step_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.step_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.walk_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.walk_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.load_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.load_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.refuted_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.refuted_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.half_map' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.half_map
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.get_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.get_map
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.pick_copy' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.pick_copy
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.entry₁_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.entry₁_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.row₁_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.row₁_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.refuted₁_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.refuted₁_eq
/-- info: 'Cleap.Tests.REP151B.six₀' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.six₀
/-- info: 'Cleap.Tests.REP151B.six₁' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.six₁
/-- info: 'Cleap.Tests.REP151B.six₂' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.six₂
/-- info: 'Cleap.Tests.REP151B.seven₀' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.seven₀
/-- info: 'Cleap.Tests.REP151B.seven₁' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.seven₁
/-- info: 'Cleap.Tests.REP151B.seven₂' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.seven₂
/-- info: 'Cleap.Tests.REP151B.right_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.right_of
/-- info: 'Cleap.Tests.REP151B.rights_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.rights_of
/-- info: 'Cleap.Tests.REP151B.of_part' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.of_part
/-- info: 'Cleap.Tests.REP151B.six_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.six_right
/-- info: 'Cleap.Tests.REP151B.seven_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.seven_right
/-- info: 'Cleap.Tests.REP151B.Fit.perm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.Fit.perm
/-- info: 'Cleap.Tests.REP151B.mem_orders' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.mem_orders
/-- info: 'Cleap.Tests.REP151B.candidates_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.candidates_sound
/-- info: 'Cleap.Tests.REP151B.each_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.each_of
/-- info: 'Cleap.Tests.REP151B.mem_union' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.mem_union
/-- info: 'Cleap.Tests.REP151B.dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.dead
/-- info: 'Cleap.Tests.REP151B.turn_turn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.turn_turn
/-- info: 'Cleap.Tests.REP151B.back_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.back_back
/-- info: 'Cleap.Tests.REP151B.back_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.back_word
/-- info: 'Cleap.Tests.REP151B.flip_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.flip_bit
/-- info: 'Cleap.Tests.REP151B.turned_code' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.turned_code
/-- info: 'Cleap.Tests.REP151B.Fit.back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.Fit.back
/-- info: 'Cleap.Tests.REP151B.six_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.six_dead
/-- info: 'Cleap.Tests.REP151B.seven_tidy' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.seven_tidy
/-- info: 'Cleap.Tests.REP151B.sevens_tidy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.sevens_tidy
/-- info: 'Cleap.Tests.REP151B.seven_dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.seven_dead
/-- info: 'Cleap.Tests.REP151B.same_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.same_iff
/-- info: 'Cleap.Tests.REP151B.flip_bits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.flip_bits
/-- info: 'Cleap.Tests.REP151B.labelled_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.labelled_one
/-- info: 'Cleap.Tests.REP151B.meet_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.meet_eq
/-- info: 'Cleap.Tests.REP151B.mem_sift' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.mem_sift
/-- info: 'Cleap.Tests.REP151B.look_eq' depends on axioms: [Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.look_eq
/-- info: 'Cleap.Tests.REP151B.rows_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.rows_eq
/-- info: 'Cleap.Tests.REP151B.has_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.has_iff
/-- info: 'Cleap.Tests.REP151B.has_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.has_eq
/-- info: 'Cleap.Tests.REP151B.value_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.value_cons
/-- info: 'Cleap.Tests.REP151B.Ordered.tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.Ordered.tail
/-- info: 'Cleap.Tests.REP151B.adds_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.adds_real
/-- info: 'Cleap.Tests.REP151B.same_rest' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.same_rest
/-- info: 'Cleap.Tests.REP151B.meets_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.meets_real
/-- info: 'Cleap.Tests.REP151B.pass_real' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.pass_real
/-- info: 'Cleap.Tests.REP151B.with_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.with_real
/-- info: 'Cleap.Tests.REP151B.next_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.next_real
/-- info: 'Cleap.Tests.REP151B.lacks_few' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.lacks_few
/-- info: 'Cleap.Tests.REP151B.after_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.after_real
/-- info: 'Cleap.Tests.REP151B.nothing_real' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.nothing_real
/-- info: 'Cleap.Tests.REP151B.pull_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.pull_perm
/-- info: 'Cleap.Tests.REP151B.alike_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.alike_perm
/-- info: 'Cleap.Tests.REP151B.covers_ended' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.covers_ended
/-- info: 'Cleap.Tests.REP151B.spec_is' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.spec_is
/-- info: 'Cleap.Tests.REP151B.specs_fit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.specs_fit
/-- info: 'Cleap.Tests.REP151B.bits_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.bits_of
/-- info: 'Cleap.Tests.REP151B.spread_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.spread_real
/-- info: 'Cleap.Tests.REP151B.told_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.told_real
/-- info: 'Cleap.Tests.REP151B.seen_real' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.seen_real
/-- info: 'Cleap.Tests.REP151B.ended_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.ended_false
/-- info: 'Cleap.Tests.REP151B.part₀' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.part₀
/-- info: 'Cleap.Tests.REP151B.part₁' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.part₁
/-- info: 'Cleap.Tests.REP151B.part₂' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.part₂
/-- info: 'Cleap.Tests.REP151B.part₃' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.part₃
/-- info: 'Cleap.Tests.REP151B.part₄' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.part₄
/-- info: 'Cleap.Tests.REP151B.part₅' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.part₅
/-- info: 'Cleap.Tests.REP151B.part₆' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.part₆
/-- info: 'Cleap.Tests.REP151B.part₇' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.part₇
/-- info: 'Cleap.Tests.REP151B.all_ended' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.all_ended
/-- info: 'Cleap.Tests.REP151B.named_perm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.named_perm
/-- info: 'Cleap.Tests.REP151B.ordered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.ordered
/-- info: 'Cleap.Tests.REP151B.not_named' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.not_named
/-- info: 'Cleap.Tests.REP151B.no_long' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.no_long
/-- info: 'Cleap.Tests.REP151B.none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.none
/-- info: 'Cleap.Tests.REP151B.kind_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.kind_empty
/-- info: 'Cleap.Tests.REP151B.kinds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.kinds
/-- info: 'Cleap.Tests.REP151B.next_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.next_bound
/-- info: 'Cleap.Tests.REP151B.possible' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.possible
/-- info: 'Cleap.Tests.REP151B.lost' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.lost
/-- info: 'Cleap.Tests.REP151B.wrong' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.wrong
/-- info: 'Cleap.Tests.REP151B.counts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP151B.counts
