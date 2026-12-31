import Cleap.Bridge.REP174Words
import Cleap.Bridge.REP181Masks
import Cleap.Tests.REP169Seven
import Cleap.Tests.REP171Two

/-!
# Cleap.Tests.REP181Four: a table with 1,961 tails and four different masks has one of two arrangements (step REP181)

doc/TASK-LEAN-AFTER-1508.md; doc/NOTE-LEAN-1508-MASKS.md; results in doc/reports/REPORT-REP181.md. This module uses
`Cleap.Bridge.REP181Masks` as another study would.

* **`arranged`**: for a table for seven fields with four tails too many whose spare words have four different masks, there are four global
  words, or the table contains step REP94's `early` or `late` arrangement. The four fields with a tight face are in all four masks, and the
  sizes of the masks are one of eight lists.
* `quartets`, **`eight_reached`**: all 32 sets of four masks over three fields that three edges with different labels connect, and how often
  each list of sizes occurs. Times 35 choices of the three fields this is the note's 1,120.
* `star_last`: a star whose centre is the last slot. `square`: two labels only, so no tree.
* **`five_tree`**: step REP169's views `five` meet each premise, and their tree is that star. So views alone don't exclude this case.
* `lone_repeats`: step REP171's views `lone` have one mask twice. They fail too, but without a tree.
-/

namespace Cleap.Tests.REP181

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest Cleap.Trace.Obs.FieldsEnv.FourMasks
open Cleap.Trace.Obs.FieldsEnv.Four (Parts Shows Nowhere)
open Minority (Sees says)
open Extra (spare)
open Support (sameBag sameBag_iff)
open Cleap.Tests.REP74 (six)
open Cleap.Tests.REP94 (early late two_kinds)

attribute [-instance] Fin.instLinearOrderPackage

set_option maxRecDepth 100000

/-! ## An actual table -/

section
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs : List α} {ms : List (List α)}

/-- **What is left of a table whose spare words have four different masks**: with four tight faces, step REP94's arrangement. -/
structure Arranged (ws : List (List α)) (xs : List α) (ms : List (List α)) : Prop where
  /-- Names for the seven fields, and one of the two kinds. All its tails are there. -/
  placed : ∃ g : Nat → α, (∀ x ≤ 6, ∀ y ≤ 6, g x = g y → x = y) ∧ ∃ k ∈ [early, late],
    (∀ b ∈ k, ∀ i, (Absent.Kind.word six 6 b.1 b.2 i).map g ∈ ws) ∧ ∀ b ∈ k, ∀ d ∈ ms, g b.1 ∈ d
  /-- The three other fields and the two questions that fail. -/
  tree : ∃ a, Right (spare ws xs) xs ms a ∧ ∃ g₁ g₂ g₃ q r, Tree (spare ws xs) xs ms a g₁ g₂ g₃ q r
  sizes : ordered (ms.map List.length) ∈ profiles

/-- **Four different masks**: four global words, or one of two arrangements. -/
theorem arranged (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (W : More 4 ws xs) (M : Masks (spare ws xs) xs ms)
    (hd : ms.Nodup) (K : ∀ q, ∃ rs, Marks (spare ws xs) xs ms q rs) :
    (∃ rs, Glues (spare ws xs) xs rs) ∨ Arranged ws xs ms := by
  have P := Four.parts_spare W hx (by omega)
  -- a field in no mask is in no word
  by_cases c : ∃ x ∈ xs, Nowhere (spare ws xs) xs x
  · obtain ⟨x, hm, no⟩ := c
    exact .inl ⟨_, Four.absent_glues P hm no⟩
  have some : ∀ x ∈ xs, ∃ d ∈ ms, x ∈ d := fun x hx => Decidable.byContradiction fun no => c ⟨x, hx, fun m hm _ w hw a => by
    obtain ⟨d, hd, e⟩ := List.mem_map.mp ((M.shows m hm).mem_iff.mp (List.mem_map_of_mem hw))
    have : x ∈ mask xs w := List.mem_filter.mpr ⟨hx, decide_eq_true a⟩
    exact no ⟨d, hd, (mem_without.mp (e ▸ this : x ∈ without m d)).1⟩⟩
  rcases four_masks P hx h₇ all M hd K with ⟨rows, S⟩ | ⟨a, R, g₁, g₂, g₃, q, r, T⟩
  · exact .inl ⟨_, FromRows.rows_glue ⟨P.size, P.nodup, P.over, P.agree⟩ S hx (by omega)⟩
  · obtain ⟨g, inj, k, hk, fields, tails⟩ := two_kinds hx h₇ all (T.nodup hx) rfl (T.faces W hx (by omega) M some)
    exact .inr ⟨⟨g, inj, k, hk, tails, fun b hb => T.full some _ ((fields _).mpr (List.mem_map_of_mem hb))⟩,
      ⟨a, R, g₁, g₂, g₃, q, r, T⟩, T.sizes hx M some⟩

end

/-! ## All patterns over three fields -/

/-- The sets of four numbers under eight. A number stands for the fields that are in a mask, one bit each. -/
def fours : List (List Nat) :=
  (List.range 8).flatMap fun a => (List.range a).flatMap fun b => (List.range b).flatMap fun c => (List.range c).map fun d => [d, c, b, a]

/-- For each of the three fields two of the masks differ just there. -/
def three (l : List Nat) : Bool := [1, 2, 4].all fun g => l.any fun x => l.any fun y => Nat.beq (x ^^^ y) g

/-- How many fields a mask has, with four more. -/
def full (x : Nat) : Nat := 4 + (x % 2 + x / 2 % 2 + x / 4)

def quartets : List (List Nat) := fours.filter three

/-- **Each of the eight lists of sizes occurs**, and how often. The other sets have fewer labels. -/
theorem eight_reached : fours.length = 70 ∧ quartets.length = 32 ∧
    profiles.map (fun p => (quartets.filter fun l => decide (ordered (l.map full) = p)).length) = [1, 6, 3, 6, 6, 3, 6, 1] := by
  decide +kernel

/-- **A star whose centre is the last slot.** -/
theorem star_last : Connects (0, 3) (1, 3) (2, 3) ∧ (0, 3) ∈ edges ∧ (1, 3) ∈ edges ∧ (2, 3) ∈ edges := by
  unfold Connects; decide +kernel

/-! ## Step REP169's views -/

/-- The masks of `five`: a field is missing, or none. -/
def fiveMasks : List (List (Fin 7)) := [[1, 2, 3, 4, 5, 6], [0, 2, 3, 4, 5, 6], [0, 1, 3, 4, 5, 6], [0, 1, 2, 3, 4, 5, 6]]

/-- The answers of the slots: in the last one `3` isn't before `4`, and `5` isn't before `6`. -/
def fiveAnswers (d : List (Fin 7)) (q : Fin 7 × Fin 7) : Bool :=
  if d = fiveMasks.getD 3 [] ∧ q ∈ [(3, 4), (4, 3), (5, 6), (6, 5)] then decide (q ∈ [(4, 3), (6, 5)]) else says q d

/-- Each view has these masks. -/
def masksOk (P : Fin 7 → List (List (Fin 7))) (ms : List (List (Fin 7))) : Bool :=
  Nat.beq ms.length 4 && ms.all (fun d => decide (mask (digits 7) d = d)) &&
    (digits 7).all fun m => sameBag ((P m).map (mask (digits 7))) (ms.map (without m))

theorem masksOk_iff {P : Fin 7 → List (List (Fin 7))} {ms : List (List (Fin 7))} (h : masksOk P ms = true) : Masks P (digits 7) ms := by
  obtain ⟨h, h₃⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨Nat.eq_of_beq_eq_true h₁, fun d hd => of_decide_eq_true (List.all_eq_true.mp h₂ d hd),
    fun m hm => sameBag_iff.mp (List.all_eq_true.mp h₃ m hm)⟩

theorem five_masks : Masks REP169.fiveViews (digits 7) fiveMasks := masksOk_iff (by decide +kernel)

/-- **Each question has marks.** -/
theorem five_marks (q : Fin 7 × Fin 7) :
    Marks REP169.fiveViews (digits 7) fiveMasks q (fiveMasks.map fun d => (d, fiveAnswers d q)) where
  slots := by rw [List.map_map]; exact .of_eq (List.map_id' _)
  shows m _ sq := by
    have h : ∀ m a b : Fin 7, m ≠ a ∧ m ≠ b → sameBag ((REP169.fiveViews m).map fun w => (mask (digits 7) w, says (a, b) w))
        ((fiveMasks.map fun d => (d, fiveAnswers d (a, b))).map fun r => (without m r.1, r.2)) = true := by decide +kernel
    exact sameBag_iff.mp (h m q.1 q.2 sq)

/-- **The step's premises allow the tree**: these views agree, their masks are different, each question has marks, and there are no four
rows. So `four_masks` gives a tree, and it is a star with its centre in the last slot. -/
theorem five_tree : fiveMasks.Nodup ∧ (∀ x ∈ digits 7, ∃ d ∈ fiveMasks, x ∈ d) ∧
    (∃ a, Right REP169.fiveViews (digits 7) fiveMasks a ∧
      ∃ g₁ g₂ g₃ q r, Tree REP169.fiveViews (digits 7) fiveMasks a g₁ g₂ g₃ q r) ∧
    (Joins fiveMasks 0 (0, 3) ∧ Joins fiveMasks 1 (1, 3) ∧ Joins fiveMasks 2 (2, 3)) ∧
    ordered (fiveMasks.map List.length) = [6, 6, 6, 7] := by
  refine ⟨by decide, by decide, ?_, by unfold Joins; decide +kernel, by decide⟩
  refine (four_masks REP169.five_parts (List.nodup_finRange 7) List.length_finRange List.mem_finRange five_masks (by decide)
    fun q => ⟨_, five_marks q⟩).resolve_left fun ⟨rows, S⟩ => REP169.five_none rows S

/-! ## Repeated masks -/

/-- The masks of step REP171's `lone`. -/
def loneMasks : List (List (Fin 7)) := [[], [1, 2, 3, 4, 5, 6], digits 7, digits 7]

/-- **The masks have to be different.** These views have no four rows either, but only the field `0` collapses, so there is no tree. -/
theorem lone_repeats : Masks REP171.lone (digits 7) loneMasks ∧ ¬ loneMasks.Nodup ∧ (¬ ∃ rows, Anchors.Shows REP171.lone (digits 7) rows) ∧
    ∀ g, Collapses loneMasks g → g = 0 :=
  ⟨masksOk_iff (by decide +kernel), by decide, REP171.lone_not, by decide +kernel⟩

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.of_key' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.of_key
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.by_key' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.by_key
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.joint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.joint
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.key_rows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.key_rows
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.both_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.both_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.mask_without' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.mask_without
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.without_comm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.without_comm
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.same_without' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.same_without
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.same_mask' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.same_mask
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.agree_off' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.agree_off
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.pick' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.pick
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.fst_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.fst_once
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.right_of_marks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.right_of_marks
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.fails_collapses' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.fails_collapses
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.key_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.key_two
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.rows_show' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.rows_show
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.mem_cols' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.mem_cols
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.forest' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.forest
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.flat' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.flat
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.eight' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.eight
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.col_at' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.col_at
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.edges_lt' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.edges_lt
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.slot_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.slot_mem
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.slot_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.slot_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.edge_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.edge_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.Collapses.joins' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.Collapses.joins
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.Joins.other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.Joins.other
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.Joins.own' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.Joins.own
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.joined' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.joined
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.tree_of_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.tree_of_fails
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.four_masks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.four_masks
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.Tree.full' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.Tree.full
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.Tree.everywhere' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.Tree.everywhere
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.Tree.nodup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.Tree.nodup
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.Tree.faces' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.Tree.faces
/-- info: 'Cleap.Trace.Obs.FieldsEnv.FourMasks.Tree.sizes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.FourMasks.Tree.sizes
/-- info: 'Cleap.Tests.REP181.arranged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP181.arranged
/-- info: 'Cleap.Tests.REP181.eight_reached' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP181.eight_reached
/-- info: 'Cleap.Tests.REP181.star_last' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP181.star_last
/-- info: 'Cleap.Tests.REP181.masksOk_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP181.masksOk_iff
/-- info: 'Cleap.Tests.REP181.five_masks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP181.five_masks
/-- info: 'Cleap.Tests.REP181.five_marks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP181.five_marks
/-- info: 'Cleap.Tests.REP181.five_tree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP181.five_tree
/-- info: 'Cleap.Tests.REP181.lone_repeats' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP181.lone_repeats

end Cleap.Tests.REP181
