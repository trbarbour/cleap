import Cleap.Bridge.REP117Final
import Cleap.Tests.REP109Seven
import Cleap.Tests.REP110Three
import Cleap.Tests.REP111Empty
import Cleap.Tests.REP112Four

/-!
# Cleap.Tests.REP117Seven: 1,959 tails for seven fields, one theorem from steps REP109 to REP112 (step REP117)

doc/TASK-LEAN-AFTER-1147.md; results in doc/reports/REPORT-REP117.md. Whether 1,959 tails can be enough for seven fields is
open.

* **`final`**: take a table with two tails too many for seven fields, and any two lists that account for its surplus. Then
  the longer and the shorter one are as `Final` says. The lists are given, so no lemma can speak about others.
* **`seven`** (an importing client): any 1,959 tails that are enough, once repeated and unknown fields are dropped.
* **`next_bound`**: if none of the seven sizes has a table for the fields `0` to `6`, then 6,399 orders are needed.
  `next_by_size`: the same with one premise for each size.
* Controls. `from_types`: the seven sizes are what REP111, REP110 and REP112 leave of REP109's list. `realised`: each size is
  the size of some two lists. `six`: with six fields the theorem fails. `other_lists`: a table has no other two lists.
-/

namespace Cleap.Tests.REP117Seven

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest
open Cleap.Trace.Obs.Coins.Any.Chain (Order Decides)
open Cleap.Trace.Obs.FieldsEnv.Extra (clean)

attribute [-instance] Fin.instLinearOrderPackage

section
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q : List α}

/-- The cases of step REP109, one after the other, for the lists that it gives. -/
theorem of_residue (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (h : Residue ws xs p q) :
    q ∉ ws ∧ 4 ≤ p.length ∧ 4 ≤ q.length ∧ (common p q).length ≤ 3 := by
  have h₇' := Nat.le_of_eq h₇.symm
  rcases h.case with ⟨rfl, _⟩ | ⟨aq, h₃, _, same⟩ | ⟨aq, lp, lq, _⟩
  · exact (h.absent (REP111Empty.empty_void h.surplus hx h₇' h.distinct h.hp)).elim
  · exact (REP110.not_same_fields hx all (Nat.le_of_succ_le h₇') h.surplus h.empty h.hp.1 h.hq.1 h.absent aq h₃ same).elim
  · exact ⟨aq, lp, lq, REP112.three_common hx h₇' h.surplus h.empty h.hp.1 h.hq.1 h.hp.2⟩

/-- **The reduction.** The table has two tails too many, and `p` and `q` are any two lists that account for its surplus, the
longer one first. Nothing else is assumed about them. -/
theorem final (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (T : TwoMore ws xs) (S : Surplus ws xs [p, q])
    (le : q.length ≤ p.length) : Final ws xs p q := by
  obtain ⟨p', q', R⟩ := REP109Seven.left hx h₇ all T
  obtain ⟨aq, lp, lq, few⟩ := of_residue hx h₇ all R
  -- the lists of step REP109 are the given ones
  have key : (p.Nodup ∧ ∀ x ∈ p, x ∈ xs) ∧ (q.Nodup ∧ ∀ x ∈ q, x ∈ xs) ∧ (p ∉ ws ∧ q ∉ ws) ∧ 4 ≤ q.length ∧
      (common p q).length ≤ 3 := by
    have P := surplus_unique S R.surplus hx (by rw [h₇]; decide)
    rcases List.mem_cons.mp (P.mem_iff.mp List.mem_cons_self) with rfl | e
    · cases List.singleton_perm_singleton.mp P.cons_inv
      exact ⟨R.hp, R.hq, ⟨R.absent, aq⟩, lq, few⟩
    · cases List.mem_singleton.mp e
      cases List.singleton_perm_singleton.mp (P.trans (List.Perm.swap ..)).cons_inv
      exact ⟨R.hq, R.hp, ⟨aq, R.absent⟩, lp, common_swap R.hp.1 R.hq.1 ▸ few⟩
  obtain ⟨hp, hq, a, l, few⟩ := key
  have room := common_room hp.1 hq.1 hp.2 hq.2
  rw [h₇] at room
  exact ⟨S, R.empty, R.distinct, hp, hq, a, size_cases.mpr ⟨le, l, few, room⟩⟩

/-- **There are two such lists.** They are those that step REP100 computes, the longer one first. -/
theorem exists_final (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (T : TwoMore ws xs) :
    Final ws xs (extras ws xs).1 (extras ws xs).2 ∨ Final ws xs (extras ws xs).2 (extras ws xs).1 := by
  have S := (T.surplus hx (Nat.le_of_eq h₇.symm)).1
  rcases Nat.le_total (extras ws xs).2.length (extras ws xs).1.length with h | h
  · exact .inl (final hx h₇ all T S h)
  · exact .inr (final hx h₇ all T S.swap h)

end

/-- **1,959 tails for seven fields, whatever they are.** -/
theorem seven {ws : List (List (Fin 7))} (h : Passes ws (wanted (digits 7)) (digits 7)) (hl : ws.length = 1959) :
    ∃ p q, Final (ws.map (clean (digits 7))) (digits 7) p q :=
  (exists_final (List.nodup_finRange 7) (by decide) List.mem_finRange
    (clean_twoMore h (hl.trans (by rw [List.length_finRange, REP62Six.low_seven])))).elim
      (⟨_, _, ·⟩) (⟨_, _, ·⟩)

/-! ## The next bound -/

section
variable {c : Ty} {F : List (Order c)}

/-- **What the question comes down to**: if there is no such table for the fields `0` to `6`, seven fields need 6,399
orders. -/
theorem next_bound (h : (Leaf.all c).length = 7) (none : ∀ ws p q, ¬ Final ws (digits 7) p q) (hd : Decides F) :
    6399 ≤ F.length := by
  refine REP109Seven.next_bound h (fun ws xs p q hx h₇ R => ?_) hd
  have all : ∀ x, x ∈ xs := fun x => Decidable.byContradiction fun no => by
    have := length_le_of_nodup (List.nodup_cons.mpr ⟨no, hx⟩) fun y _ => y.mem_all
    rw [List.length_cons, h₇, h] at this
    exact absurd this (by decide)
  obtain ⟨p, q, D⟩ : ∃ p q, Final ws xs p q := (exists_final hx h₇ all R.table).elim (⟨_, _, ·⟩) (⟨_, _, ·⟩)
  -- each field gets its place as a name
  have lt (x : Leaf c) : Absent.pos x xs < 7 := by
    have := Absent.pos_list (s := 0) hx ▸ List.mem_map_of_mem (f := fun x => 0 + Absent.pos x xs) (all x)
    have := (List.mem_range'_1.mp this).2
    rwa [h₇, Nat.zero_add, Nat.zero_add] at this
  have D := D.map hx (f := fun x => (⟨Absent.pos x xs, lt x⟩ : Fin 7)) fun x hx y hy e =>
    Absent.pos_inj hx hy (congrArg Fin.val e)
  have e : xs.map (fun x => (⟨Absent.pos x xs, lt x⟩ : Fin 7)) = digits 7 := by
    refine List.map_inj_right (f := Fin.val) (fun _ _ => Fin.eq_of_val_eq) |>.mp ?_
    rw [List.map_map]
    have := Absent.pos_list (s := 0) hx
    rw [h₇] at this
    refine Eq.trans (List.map_congr_left fun x _ => (Nat.zero_add _).symm) (this.trans ?_)
    decide
  exact none _ _ _ (e ▸ D)

/-- **One size at a time.** -/
theorem next_by_size (h : (Leaf.all c).length = 7)
    (none : ∀ s ∈ sevenSizes, ∀ ws p q, Final ws (digits 7) p q → size p q ≠ s) (hd : Decides F) : 6399 ≤ F.length :=
  next_bound h (fun ws p q D => none _ D.size ws p q D rfl) hd

end

/-! ## Controls -/

/-- **From 14 types to seven**: step REP110 takes the first out, and step REP112 those with four common fields. -/
theorem from_types : REP109Seven.typeList.filter (fun s => decide (s ≠ (3, 3, 3)) && decide (s.2.2 ≤ 3)) = sevenSizes := by
  decide +kernel

/-- Two lists for each size. Whether they are the extra lists of a table is what is open. -/
def pairs : List (List (Fin 7) × List (Fin 7)) :=
  [([0, 1, 2, 3], [3, 4, 5, 6]), ([0, 1, 2, 3], [2, 3, 4, 5]), ([0, 1, 2, 3], [1, 2, 3, 4]), ([0, 1, 2, 3, 4], [3, 4, 5, 6]),
    ([0, 1, 2, 3, 4], [2, 3, 4, 5]), ([0, 1, 2, 3, 4], [2, 3, 4, 5, 6]), ([0, 1, 2, 3, 4, 5], [3, 4, 5, 6])]

/-- **No size is void** by counting fields alone. -/
theorem realised : pairs.map (fun v => size v.1 v.2) = sevenSizes := by decide +kernel

/-- **Six fields are too few** for `final`: step REP112's table has two absent lists with four common fields. -/
theorem six : let p : List (Fin 6) := [0, 1, 2, 3]; let q : List (Fin 6) := [1, 0, 3, 2]
    TwoMore REP112.sixTable (digits 6) ∧ Surplus REP112.sixTable (digits 6) [p, q] ∧ ¬ Final REP112.sixTable (digits 6) p q :=
  ⟨REP112.six_fields.1.twoMore (List.nodup_finRange 6) (by decide) REP112.six_fields.2.1, REP112.six_fields.1, fun h =>
    absurd h.size (by decide +kernel)⟩

/-- **Two statements about a table are about the same lists**, whichever way they were found. With the longer one first they
are equal, unless both have one length. -/
theorem other_lists {ws : List (List (Fin 7))} {p q p' q' : List (Fin 7)} (h : Final ws (digits 7) p q)
    (h' : Final ws (digits 7) p' q') : (p' = p ∧ q' = q) ∨ (p' = q ∧ q' = p ∧ p.length = q.length) := by
  rcases h.unique h'.surplus (List.nodup_finRange 7) (by decide) with e | ⟨rfl, rfl⟩
  · exact .inl e
  · exact .inr ⟨rfl, rfl, Nat.le_antisymm (size_cases.mp h'.size).1 (size_cases.mp h.size).1⟩

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.size_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rest.size_cases
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.common_swap' depends on axioms: [propext] -/
#guard_msgs in #print axioms Rest.common_swap
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Final.table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rest.Final.table
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Final.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rest.Final.unique
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.Final.map' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rest.Final.map
/-- info: 'Cleap.Tests.REP117Seven.of_residue' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms of_residue
/-- info: 'Cleap.Tests.REP117Seven.final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms final
/-- info: 'Cleap.Tests.REP117Seven.exists_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exists_final
/-- info: 'Cleap.Tests.REP117Seven.seven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seven
/-- info: 'Cleap.Tests.REP117Seven.next_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms next_bound
/-- info: 'Cleap.Tests.REP117Seven.next_by_size' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms next_by_size
/-- info: 'Cleap.Tests.REP117Seven.from_types' does not depend on any axioms -/
#guard_msgs in #print axioms from_types
/-- info: 'Cleap.Tests.REP117Seven.realised' depends on axioms: [propext] -/
#guard_msgs in #print axioms realised
/-- info: 'Cleap.Tests.REP117Seven.six' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms six
/-- info: 'Cleap.Tests.REP117Seven.other_lists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms other_lists

end Cleap.Tests.REP117Seven
