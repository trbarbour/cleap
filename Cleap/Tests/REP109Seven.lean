import Cleap.Bridge.REP109Rest
import Cleap.Tests.REP89Join
import Cleap.Tests.REP94Four
import Cleap.Tests.REP95Three
import Cleap.Tests.REP100Cases

/-!
# Cleap.Tests.REP109Seven: 1,959 tails for seven fields, what is left (step REP109)

doc/TASK-LEAN-AFTER-1033.md; results in doc/reports/REPORT-REP109.md. Whether 1,959 tails can be enough for seven fields is
open. Here is what such tails would have to be.

* `settled`: step REP100's theorem without its premise, by step REP89.
* `four_fields`: with six fields or more one absent tail has four fields or more, by step REP95. The names of the fields are
  free.
* **`left`**, **`seven_left`** (an importing client): two lists account for the surplus. One is empty, or both have the same three
  fields, or both have four fields or more and at most four in common. `three_same`: the review's implication by itself.
  `types`: 14 triples of the two lengths and the number of common fields. `equal`: two equal lists have three or four fields.
  `four_common`: with four common fields the tails without one of them are those of step REP94's lists.
* **`next_bound`**: if none of these cases has a table, 6,399 orders are needed.
* Controls, all for five fields. `mixed`: lists of three and four fields, two of them common. `all_common`: five common fields.
  So the restrictions need the two fields more. `each_case`: none of the three cases is void. `alone`: from `mixed`, a table for
  four fields without one tail of three. `wrong_lists`: other lists are refused.
-/

namespace Cleap.Tests.REP109Seven

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest
open Cleap.Trace.Obs.Coins.Any.Chain (Order Decides least_by)
open Cleap.Trace.Obs.FieldsEnv.Extra (OneMore clean)
open Cleap.Tests.REP100Cases (table counts counts_iff Settled)

attribute [-instance] Fin.instLinearOrderPackage

/-! ## Seven fields -/

section
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q : List α}

/-- **1,958 tails are never enough** (step REP89), in the form that step REP100 asks for. -/
theorem no_one (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (us : List (List α)) : ¬ OneMore us xs := fun O => by
  have := REP89Join.two_more hx h₇ all O.passes
  rw [O.size, h₇, REP62Six.low_seven] at this
  exact absurd this (by decide)

/-- **One absent tail has four fields or more**, for any fields: they get numbers as names. -/
theorem four_fields {f : α → Nat} (hf : ∀ x y, f x = f y → x = y) (hx : xs.Nodup) (h₆ : 6 ≤ xs.length) {w : List α}
    (hw : w.Nodup) (ho : ∀ x ∈ w, x ∈ xs) (S : FieldsEnv.Surplus ws w xs) : 4 ≤ w.length := by
  have := REP95.at_least_four (nodup_map hx fun x _ y _ => hf x y) (by rw [List.length_map]; exact h₆)
    (nodup_map hw fun x _ y _ => hf x y) (fun y hy => by
      obtain ⟨x, h, rfl⟩ := List.mem_map.mp hy
      exact List.mem_map_of_mem (ho x h)) (S.map hf)
  rwa [List.length_map] at this

/-- **What is left** of a table with 1,959 tails for seven fields. -/
theorem left (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (T : TwoMore ws xs) : ∃ p q, Residue ws xs p q := by
  refine (residue T hx (Nat.le_of_eq h₇.symm) (fun x h vs w hw ho S => ?_) fun ms hd h =>
    REP94.four hx h₇ all hd h).resolve_left fun ⟨v, _, O⟩ => no_one hx h₇ all _ O
  have h₆ : 6 ≤ (without x xs).length := by have := without_length hx h; omega
  exact four_fields (fun a b => Absent.pos_inj (all a) (all b)) (hx.sublist List.filter_sublist) h₆ hw ho S

/-- **The review's implication**: if the absent list has three fields, the other one is empty or has the same. -/
theorem three_same (h : Residue ws xs p q) (h₃ : p.length = 3) (hq : q ≠ []) : ∀ x, x ∈ p ↔ x ∈ q := by
  rcases h.case with ⟨e, _⟩ | ⟨_, _, _, s⟩ | ⟨_, l, _, _⟩
  · exact absurd e hq
  · exact s
  · omega

/-- **Two equal lists** have three fields or four. -/
theorem equal (h : Residue ws xs p p) : p.length = 3 ∨ p.length = 4 := by
  have e : common p p = p := List.filter_eq_self.mpr fun x hx => decide_eq_true hx
  rcases h.case with ⟨rfl, h₂⟩ | ⟨_, h₃, _, _⟩ | ⟨_, h₄, _, few⟩
  · cases h₂
  · exact .inl h₃
  · rw [e] at few; exact .inr (Nat.le_antisymm few h₄)

/-- **14 types** are left if no list is empty: the longer length, the shorter one, and the number of common fields. -/
def typeList : List (Nat × Nat × Nat) := [(3, 3, 3), (4, 4, 1), (4, 4, 2), (4, 4, 3), (4, 4, 4), (5, 4, 2), (5, 4, 3), (5, 4, 4),
  (5, 5, 3), (5, 5, 4), (6, 4, 3), (6, 4, 4), (6, 5, 4), (7, 4, 4)]

theorem types (h₇ : xs.length = 7) (h : Residue ws xs p q) (hq : q ≠ []) (le : q.length ≤ p.length) :
    (p.length, q.length, (common p q).length) ∈ typeList := by
  have room := common_room h.hp.1 h.hq.1 h.hp.2 h.hq.2
  rw [h₇] at room
  rcases h.case with ⟨e, _⟩ | ⟨_, l, l', s⟩ | ⟨_, l, l', few⟩
  · exact absurd e hq
  · have e : common p q = p := List.filter_eq_self.mpr fun x hx => decide_eq_true ((s x).mp hx)
    rw [e, l, l']; exact List.mem_cons_self
  · have key : ∀ c < 5, ∀ k < 8, ∀ j < 8, 4 ≤ k ∧ 4 ≤ j ∧ j ≤ k ∧ k + j ≤ 7 + c →
        typeList.contains (k, j, c) = true := by decide +kernel
    have a := length_le_of_nodup h.hp.1 h.hp.2
    have b := length_le_of_nodup h.hq.1 h.hq.2
    rw [h₇] at a b
    exact List.contains_iff_mem.mp (key _ (Nat.lt_succ_of_le few) _ (Nat.lt_succ_of_le a) _ (Nat.lt_succ_of_le b)
      ⟨l, l', le, room⟩)

/-- **Four common fields**: the tails without one of these are those of step REP94's `early` or `late`. -/
theorem four_common (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (h : Residue ws xs p q)
    (h₄ : (common p q).length = 4) :
    ∃ g : Nat → α, (∀ x ≤ 6, ∀ y ≤ 6, g x = g y → x = y) ∧ ∃ k ∈ [REP94.early, REP94.late],
      (∀ x, x ∈ common p q ↔ x ∈ k.map fun b => g b.1) ∧
      ∀ b ∈ k, ∀ i, (Absent.Kind.word REP74.six 6 b.1 b.2 i).map g ∈ ws :=
  REP94.two_kinds hx h₇ all (h.hp.1.sublist List.filter_sublist) h₄
    (common_tight h.surplus hx (by rw [h₇]; decide) h.empty h.hp.2 h.hq.2)

end

/-- **Step REP100's theorem without a premise.** -/
theorem settled {ws : List (List (Fin 7))} (h : Passes ws (wanted (digits 7)) (digits 7)) (hl : ws.length = 1959) :
    ∃ p q : List (Fin 7), Rest.Surplus (ws.map (clean (digits 7))) (digits 7) [p, q] ∧ (ws.map (clean (digits 7))).Nodup ∧
      p ∉ ws.map (clean (digits 7)) ∧ p ≠ [] ∧ (q = [] ∨ q ∉ ws.map (clean (digits 7)) ∧ q ≠ []) :=
  REP100Cases.seven_settled (no_one (List.nodup_finRange 7) (by decide) List.mem_finRange) h hl

/-- **1,959 tails for seven fields, whatever they are**: without repetitions they are one of the cases. -/
theorem seven_left {ws : List (List (Fin 7))} (h : Passes ws (wanted (digits 7)) (digits 7)) (hl : ws.length = 1959) :
    ∃ p q, Residue (ws.map (clean (digits 7))) (digits 7) p q :=
  left (List.nodup_finRange 7) (by decide) List.mem_finRange
    (clean_twoMore h (hl.trans (by rw [show (digits 7).length = 7 by decide, REP62Six.low_seven])))

/-! ## Orders -/

section
variable {c : Ty} {F : List (Order c)}

/-- What a table for `k` fields that are left would need, if no case has a table. -/
def bound (k : Nat) : Nat := if k = 7 then 1960 else low k

/-- **The next bound**: if no case has a table, seven fields need 6,399 orders. -/
theorem next_bound (h : (Leaf.all c).length = 7) (none : ∀ (ws : List (List (Leaf c))) (xs p q : List (Leaf c)), xs.Nodup →
    xs.length = 7 → ¬ Residue ws xs p q) (hd : Decides F) : 6399 ≤ F.length := by
  have := least_by (t := bound) (fun ws xs hx hp => ?_) hd
  · rwa [h, show total bound 7 = 6399 by decide +kernel] at this
  · unfold bound
    by_cases e : xs.length = 7
    · rw [ite_eq_left e]
      have all : ∀ x, x ∈ xs := fun x => Decidable.byContradiction fun no => by
        have := length_le_of_nodup (List.nodup_cons.mpr ⟨no, hx⟩) fun y _ => y.mem_all
        rw [List.length_cons, e, h] at this
        exact absurd this (by decide)
      refine Nat.lt_of_le_of_ne (REP89Join.two_more hx e all hp) fun e' => ?_
      obtain ⟨p, q, R⟩ := left hx e all (clean_twoMore hp (e'.symm.trans (by rw [e, REP62Six.low_seven])))
      exact none _ xs p q hx e R
    · rw [ite_eq_right e]
      exact hp.length hx

end

/-! ## Five fields -/

/- `scripts/rep109/tables.py` counts the same tables. -/

def mixedTable : List (List (Fin 5)) := table [
  0, 12, 13, 14, 15, 23, 24, 25, 35, 43, 45, 213, 312, 341, 342, 421, 521, 531, 532, 534, 541, 542, 1234, 1253,
  1254, 1345, 1352, 1425, 1432, 1543, 2145, 2315, 2345, 2431, 2451, 3214, 3251, 3254, 3514, 4123, 4152, 4253, 4315,
  4352, 4513, 5123, 5124, 5243, 12435, 14523, 15324, 21354, 24153, 25143, 25341, 31245, 31542, 34215, 34512, 35241,
  41325, 42351, 45321, 51342, 52314, 54213, 54312]

/-- **Three fields and four**: both lists are absent, and they have only two fields in common. So `three_same` fails for five
fields. -/
theorem mixed : Settled mixedTable [0, 1, 2] [0, 1, 3, 4] ∧ [0, 1, 2] ∉ mixedTable ∧ [0, 1, 3, 4] ∉ mixedTable :=
  have a : [0, 1, 2] ∉ mixedTable ∧ [0, 1, 3, 4] ∉ mixedTable := by decide +kernel
  ⟨REP100Cases.settled (by decide +kernel) (by decide +kernel) (by decide +kernel) (.inl a), a⟩

/-- **From this table one with four fields and one absent tail**: without the field `3`, that only the second list has. With
seven fields the same step gives a table that step REP95 excludes. -/
theorem alone : FieldsEnv.Surplus (keep (without 3 (digits 5)) mixedTable) [0, 1, 2] (without 3 (digits 5)) :=
  lone mixed.1.surplus (List.nodup_finRange 5) (by decide) mixed.1.two.passes.1 (fun y _ => List.mem_finRange y)
    (fun y _ => List.mem_finRange y) mixed.2.1 (by decide) (by decide)

/-- **Five common fields**: step REP100's table with two equal lists. So `common p q` can have more than four fields. -/
theorem all_common : Settled REP100Cases.sameTable [0, 1, 2, 3, 4] [0, 1, 2, 3, 4] ∧
    (common [0, 1, 2, 3, 4] ([0, 1, 2, 3, 4] : List (Fin 5))).length = 5 := ⟨REP100Cases.same, by decide⟩

def longTable : List (List (Fin 5)) := table [
  0, 12, 13, 14, 15, 23, 24, 25, 43, 53, 54, 321, 341, 342, 345, 351, 352, 421, 451, 452, 521, 1243, 1324, 1325,
  1354, 1423, 1425, 1453, 1523, 1524, 2134, 2314, 2315, 2354, 2413, 2415, 2453, 2513, 2514, 4312, 4315, 4325, 5312,
  5314, 5324, 5412, 5413, 5423, 12345, 12534, 15432, 21435, 25431, 31452, 32154, 32451, 34125, 35124, 35421, 41352,
  42153, 42351, 45123, 45321, 51342, 52143, 52341]

/-- What is checked for a case. -/
theorem residue_of {ws : List (List (Fin 5))} {p q : List (Fin 5)} (h : counts ws [p, q] = true) (ho : [] ∈ ws) (hd : ws.Nodup)
    (hp : p.Nodup) (hq : q.Nodup) (a : p ∉ ws) (k : Case ws p q) : Residue ws (digits 5) p q :=
  ⟨(counts_iff h).twoMore (List.nodup_finRange 5) (by decide) ho, hd, counts_iff h, ⟨hp, fun x _ => List.mem_finRange x⟩,
    ⟨hq, fun x _ => List.mem_finRange x⟩, a, k⟩

/-- **None of the three cases is void** for five fields. -/
theorem each_case : Residue REP100Cases.emptyTable (digits 5) [0, 1, 2, 3, 4] [] ∧
    Residue REP100Cases.apartTable (digits 5) [2, 1, 0] [0, 1, 2] ∧ Residue longTable (digits 5) [0, 1, 2, 3] [1, 0, 3, 2] :=
  ⟨residue_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (.one rfl (by decide)),
    residue_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (.three (by decide +kernel) rfl rfl (by decide)),
    residue_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel)
      (.long (by decide +kernel) (by decide) (by decide) (by decide))⟩

/-- Other lists, and a table without its empty tail. -/
theorem wrong_lists : counts longTable [[0, 1, 2, 3], [0, 1, 3, 2]] = false ∧
    counts mixedTable [[0, 1, 2, 3], [1, 0, 3, 2]] = false ∧ counts (longTable.drop 1) [[0, 1, 2, 3], [1, 0, 3, 2]] = false := by
  decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.lone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rest.lone
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Surplus.swap' depends on axioms: [propext] -/
#guard_msgs in #print axioms Rest.Surplus.swap
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.mem_common' depends on axioms: [propext] -/
#guard_msgs in #print axioms Rest.mem_common
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.common_tight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rest.common_tight
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.split_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms Rest.split_length
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.common_room' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rest.common_room
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.same_fields' depends on axioms: [propext] -/
#guard_msgs in #print axioms Rest.same_fields
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Residue.empty' depends on axioms: [propext] -/
#guard_msgs in #print axioms Rest.Residue.empty
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.empty_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rest.empty_two
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.residue' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rest.residue
/-- info: 'Cleap.Tests.REP109Seven.no_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_one
/-- info: 'Cleap.Tests.REP109Seven.four_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms four_fields
/-- info: 'Cleap.Tests.REP109Seven.left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms left
/-- info: 'Cleap.Tests.REP109Seven.three_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms three_same
/-- info: 'Cleap.Tests.REP109Seven.equal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms equal
/-- info: 'Cleap.Tests.REP109Seven.types' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms types
/-- info: 'Cleap.Tests.REP109Seven.four_common' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms four_common
/-- info: 'Cleap.Tests.REP109Seven.settled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms settled
/-- info: 'Cleap.Tests.REP109Seven.seven_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seven_left
/-- info: 'Cleap.Tests.REP109Seven.next_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms next_bound
/-- info: 'Cleap.Tests.REP109Seven.mixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mixed
/-- info: 'Cleap.Tests.REP109Seven.alone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms alone
/-- info: 'Cleap.Tests.REP109Seven.all_common' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms all_common
/-- info: 'Cleap.Tests.REP109Seven.residue_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms residue_of
/-- info: 'Cleap.Tests.REP109Seven.each_case' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms each_case
/-- info: 'Cleap.Tests.REP109Seven.wrong_lists' depends on axioms: [propext] -/
#guard_msgs in #print axioms wrong_lists

end Cleap.Tests.REP109Seven
