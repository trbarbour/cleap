import Cleap.Tests.REP197AJoin
import Cleap.Tests.REP202Check

/-!
# Cleap.Tests.REP202Twelve: the twelve patterns of a list with three fields (step REP202)

doc/TASK-LEAN-AFTER-1635.md (#1702), "REP202"; results in doc/reports/REPORT-REP202.md. Step REP197A leaves 4,405 patterns by its
kernel check and 4,393 by its program. The difference is one class of twelve patterns, `twelve`.

* **`excluded`**: step REP202's check refuses it, in line and with each ring. **`no_table`**: so no table has this pattern, in any order
  of the fields and lists. No premise.
* **`remains`**, **`exact`**: what is left of a table with 1,961 tails is one of `patterns`, which are step REP197A's without this class.
* Controls: `was_left`, `needs_both`, `short_list`, `passes`, `shared_order`, `ring_occurs`.
-/

namespace Cleap.Tests.REP202

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv
open Cleap.Trace.Obs.Coins.Any.Chain (Order Decides)
open Rest.Lists (pattern Extras)
open Open.Several.Bare (every)
open Orders (Rule fits)
open REP169 (Left)
open REP186A (Absent)
open REP195 (rules)
open REP197 (every_of)

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## The class -/

/-- **The class of twelve patterns**: the lists have the fields `01246`, `01356`, `23456` and `456`. -/
def twelve : List (List Bool) := REP197.of [3, 3, 5, 6, 13, 14, 15]

/-- The field in all lists comes first in the search. -/
theorem first_field : facesFirst twelve = [true, true, true, true] :: REP197.of [13, 14, 3, 3, 5, 6] := by decide +kernel

/-- The faces of a field in all lists: step REP152's six tables come first. Two halves make the parts alike. -/
noncomputable def part (a : Nat) (some : List REP186.Face → List REP186.Face) : Bool :=
  branch none 3 rules twelve [true, true, true, true] (REP197.of [13, 14, 3, 3, 5, 6]) (List.range 7) ⟨[], [], []⟩ a (some (faces none a))

/-! The search in which the field in all lists has the name `a`, for fields in line. Each proof takes the kernel 2 to 13 s. -/

theorem line_0a : part 0 (·.take 3) = true := by decide +kernel
theorem line_0b : part 0 (·.drop 3) = true := by decide +kernel
theorem line_1a : part 1 (·.take 3) = true := by decide +kernel
theorem line_1b : part 1 (·.drop 3) = true := by decide +kernel
theorem line_2a : part 2 (·.take 3) = true := by decide +kernel
theorem line_2b : part 2 (·.drop 3) = true := by decide +kernel
theorem line_3a : part 3 (·.take 3) = true := by decide +kernel
theorem line_3b : part 3 (·.drop 3) = true := by decide +kernel
theorem line_4a : part 4 (·.take 3) = true := by decide +kernel
theorem line_4b : part 4 (·.drop 3) = true := by decide +kernel
theorem line_5a : part 5 (·.take 3) = true := by decide +kernel
theorem line_5b : part 5 (·.drop 3) = true := by decide +kernel
theorem line_6a : part 6 (·.take 3) = true := by decide +kernel
theorem line_6b : part 6 (·.drop 3) = true := by decide +kernel

/-- **With the fields in line** there is no way. -/
theorem line : refuted none 3 rules twelve (facesFirst twelve) (List.range 7) ⟨[], [], []⟩ = true := by
  rw [first_field]
  refine refuted_cons fun a ha => ?_
  match a, List.mem_range.mp ha with
  | 0, _ => exact branch_split 3 line_0a line_0b
  | 1, _ => exact branch_split 3 line_1a line_1b
  | 2, _ => exact branch_split 3 line_2a line_2b
  | 3, _ => exact branch_split 3 line_3a line_3b
  | 4, _ => exact branch_split 3 line_4a line_4b
  | 5, _ => exact branch_split 3 line_5a line_5b
  | 6, _ => exact branch_split 3 line_6a line_6b

/-- **With the three fields of the short list in a ring** there is none either. -/
theorem ring : ∀ k < 5, refuted (some k) 3 rules twelve (facesFirst twelve) (List.range 7) ⟨[], [], []⟩ = true := by decide +kernel

theorem twelve_ways : REP202.apt twelve = true ∧ shorts twelve = [3] := by decide +kernel

/-- **The check refuses the class.** -/
theorem excluded : excludes rules twelve = true := by
  refine Bool.and_eq_true_iff.mpr ⟨twelve_ways.1, ?_⟩
  rw [twelve_ways.2]
  refine every_of fun w hw => ?_
  rcases List.mem_cons.mp hw with rfl | hw
  · exact line
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw
    exact ring k (List.mem_range.mp hk)

section
variable {α : Type} [DecidableEq α] {ws rs rs' : List (List α)} {xs ys : List α}

/-- **No table has four absent lists with one of the twelve patterns**, however its fields and lists are ordered. No premise. -/
theorem no_table (E : Extras ws xs rs) (hx : xs.Nodup) (h₇ : xs.length = 7) (h₄ : rs.length = 4) (ne : ∀ r ∈ rs, r ≠ [])
    (hy : ys.Perm xs) (p : rs.Perm rs') : pattern ys rs' ≠ twelve := fun e =>
  excludes_sound REP197A.known (REP197.perm_lists E p) hx h₇ (p.length_eq ▸ h₄) (fun r hr => ne r (p.mem_iff.mpr hr)) hy (e ▸ excluded)

/-! ## What is left -/

/-- **The patterns that are left**: those of step REP197A that the new check doesn't refuse. -/
noncomputable def patterns : List (List (List Bool)) := REP197A.patterns.filter fun ms => !excludes rules ms

/-- **What is left of a table with 1,961 tails for seven fields**: four absent lists with one of these patterns. No premise. -/
theorem remains (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (L : Left ws xs) :
    ∃ rs, Absent ws xs rs ∧ ∃ ys : List α, ys.Perm xs ∧ pattern ys rs ∈ patterns := by
  obtain ⟨rs, A, ys, p, h⟩ := REP197A.remains hx h₇ all L
  refine ⟨rs, A, ys, p, List.mem_filter.mpr ⟨h, ?_⟩⟩
  have ne : ∀ r ∈ rs, r ≠ [] := fun r hr e => A.none r hr (e ▸ A.extras.empty)
  rw [Bool.eq_false_iff.mpr (excludes_sound REP197A.known A.extras hx h₇ A.four ne p)]; rfl

end

/-- **Exactly what is missing.** Seven fields need at least 6,401 orders if and only if no table has four absent lists with a pattern of
`patterns`. -/
theorem exact {c : Ty} (h : (Leaf.all c).length = 7) : (∀ F : List (Order c), Decides F → 6401 ≤ F.length) ↔
    ∀ ws rs, Left ws (digits 7) → Absent ws (digits 7) rs → ∀ ys : List (Fin 7), ys.Perm (digits 7) → pattern ys rs ∉ patterns :=
  (REP169.exact h).trans ⟨fun no ws _ L => (no ws L).elim, fun no ws L =>
    have ⟨rs, A, ys, p, m⟩ := remains (List.nodup_finRange 7) List.length_finRange List.mem_finRange L
    no ws rs L A ys p m⟩

/-! ## Controls -/

/-- **The class was left by step REP197A**: its orders fit the rules, it has no star, and the check before says nothing of it. -/
theorem was_left : REP197A.open_ twelve = true := by decide +kernel

/-- **Known faces alone don't exclude the class**: it needs the order rules as well. -/
theorem needs_both : excludes [] twelve = false := by decide +kernel

/-- **The control of step REP197**, in another class: the new check refuses it, and the order rules did so alone. -/
theorem short_list : let ms := REP197.of [0, 1, 3, 6, 13, 14, 15]
    (excludes rules ms, REP197.excludes rules ms, fits rules ms) = (true, false, false) := by decide +kernel

/-- **A list with three fields can pass**: this pattern differs from `twelve` in one place, where the field `5` is in all lists. -/
theorem passes : let ms := REP197.of [3, 3, 5, 6, 13, 15, 15]
    REP202.apt ms = true ∧ shorts ms = [3] ∧ excludes rules ms = false := by decide +kernel

/-- **The order of a shared list counts.** These faces without `0` and without `1` lack the same list and agree. If the second one had this
list backwards, they wouldn't. -/
theorem shared_order : let x := (faces none 0).getD 70 ⟨0, [], 0, 0, []⟩
    let y := (faces none 1).getD 70 ⟨0, [], 0, 0, []⟩
    let back := y.lack.reverse
    (x.lack = y.lack ∧ y.lack.length = 5) ∧ agree none x y = true ∧
      agree none x ⟨y.at_, back, y.table, REP186.mark back, y.keys⟩ = false := by decide +kernel

/-! ## A ring for three fields -/

/-- Whether the second list is the first one in some order. -/
def rearranged : List (List Nat) → List (List Nat) → Bool
  | [], l => l.isEmpty
  | x :: xs, l => l.elem x && rearranged xs (l.erase x)

theorem rearranged_perm : ∀ {xs l : List (List Nat)}, rearranged xs l = true → xs.Perm l
  | [], _, h => List.isEmpty_iff.mp h ▸ .nil
  | x :: _, _, h =>
    have ⟨m, h⟩ := Bool.and_eq_true_iff.mp h
    ((rearranged_perm h).cons x).trans (Extra.take_out (List.elem_iff.mp m)).symm

/-- **A ring does occur**, for three fields: this table has `01`, `12` and `20`, and lacks `012` alone. So no lemma about one list with
three fields says that its fields stand in line, and the check has to try the rings. -/
theorem ring_occurs : Rest.Surplus [[], [0, 1], [1, 2], [2, 0], [0, 2, 1], [1, 0, 2]] [0, 1, 2] [[0, 1, 2]] :=
  ⟨by decide, by decide, fun m hm => rearranged_perm ((by decide : ∀ m ∈ [0, 1, 2], rearranged
    ([[], [0, 1], [1, 2], [2, 0], [0, 2, 1], [1, 0, 2]].map (without m)) ([[0, 1, 2]].map (without m) ++ Extra.targets [0, 1, 2] m) = true) m hm)⟩

end Cleap.Tests.REP202

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Ring.one_of_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Ring.one_of_two
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Ring.three_nodup' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Ring.three_nodup
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Ring.line_or_ring' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Ring.line_or_ring
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Ring.places' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Ring.places
/-- info: 'Cleap.Tests.REP202.table_eq' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.table_eq
/-- info: 'Cleap.Tests.REP202.refuted_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.refuted_cons
/-- info: 'Cleap.Tests.REP202.branch_split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.branch_split
/-- info: 'Cleap.Tests.REP202.every_way' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.every_way
/-- info: 'Cleap.Tests.REP202.order_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.order_all
/-- info: 'Cleap.Tests.REP202.same_cut' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.same_cut
/-- info: 'Cleap.Tests.REP202.name_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.name_pos
/-- info: 'Cleap.Tests.REP202.face_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.face_of
/-- info: 'Cleap.Tests.REP202.full_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.full_mem
/-- info: 'Cleap.Tests.REP202.heeded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.heeded
/-- info: 'Cleap.Tests.REP202.agreed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.agreed
/-- info: 'Cleap.Tests.REP202.lookup_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.lookup_map
/-- info: 'Cleap.Tests.REP202.never' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.never
/-- info: 'Cleap.Tests.REP202.front_perm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.front_perm
/-- info: 'Cleap.Tests.REP202.arranged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.arranged
/-- info: 'Cleap.Tests.REP202.excludes_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.excludes_sound
/-- info: 'Cleap.Tests.REP202.first_field' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.first_field
/-- info: 'Cleap.Tests.REP202.line_0a' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.line_0a
/-- info: 'Cleap.Tests.REP202.line_0b' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.line_0b
/-- info: 'Cleap.Tests.REP202.line_1a' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.line_1a
/-- info: 'Cleap.Tests.REP202.line_1b' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.line_1b
/-- info: 'Cleap.Tests.REP202.line_2a' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.line_2a
/-- info: 'Cleap.Tests.REP202.line_2b' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.line_2b
/-- info: 'Cleap.Tests.REP202.line_3a' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.line_3a
/-- info: 'Cleap.Tests.REP202.line_3b' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.line_3b
/-- info: 'Cleap.Tests.REP202.line_4a' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.line_4a
/-- info: 'Cleap.Tests.REP202.line_4b' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.line_4b
/-- info: 'Cleap.Tests.REP202.line_5a' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.line_5a
/-- info: 'Cleap.Tests.REP202.line_5b' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.line_5b
/-- info: 'Cleap.Tests.REP202.line_6a' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.line_6a
/-- info: 'Cleap.Tests.REP202.line_6b' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.line_6b
/-- info: 'Cleap.Tests.REP202.line' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.line
/-- info: 'Cleap.Tests.REP202.ring' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.ring
/-- info: 'Cleap.Tests.REP202.twelve_ways' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.twelve_ways
/-- info: 'Cleap.Tests.REP202.excluded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.excluded
/-- info: 'Cleap.Tests.REP202.no_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.no_table
/-- info: 'Cleap.Tests.REP202.remains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.remains
/-- info: 'Cleap.Tests.REP202.exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.exact
/-- info: 'Cleap.Tests.REP202.was_left' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.was_left
/-- info: 'Cleap.Tests.REP202.needs_both' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.needs_both
/-- info: 'Cleap.Tests.REP202.short_list' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.short_list
/-- info: 'Cleap.Tests.REP202.passes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.passes
/-- info: 'Cleap.Tests.REP202.shared_order' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.shared_order
/-- info: 'Cleap.Tests.REP202.rearranged_perm' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.rearranged_perm
/-- info: 'Cleap.Tests.REP202.ring_occurs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP202.ring_occurs
