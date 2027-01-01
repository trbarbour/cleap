import Cleap.Bridge.REP192Names
import Cleap.Tests.REP150Six
import Cleap.Tests.REP192Search

/-!
# Cleap.Tests.REP192Four: a field that two absent lists lack, with three and four fields (step REP192)

doc/TASK-LEAN-AFTER-1570.md (#1635), "REP192"; results in doc/reports/REPORT-REP192.md. This module uses `Cleap.Bridge.REP192Full` and
`Cleap.Bridge.REP192Names` as another study would. A table for six fields lacks just `p` and `q`, with three fields and four.

* **`one_common`**: they don't have just one field in common. The certificates of `REP192Search` are for this.
* **`two_common`, `three_common`**: nor two, nor all three. This follows from step REP150.
* **`three_four`**: so no table for six fields lacks just two such lists.
* `counted`: the lists are 12, 36 and 24, and these are all 72. `classes`: the twelve are six up to reading backwards.
* Controls: `one_more`, `one_fewer`: if one count of the table is changed, the certificate proves nothing. `not_other`: nor for another list,
  nor without its last step. `five_fields`: with five fields there is such a table.
-/

namespace Cleap.Tests.REP192

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.REP192 Reuse Open Pairs
open Absent (Word)
open REP150 (S₆ close no_near)

attribute [-instance] Fin.instLinearOrderPackage

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## One common field -/

/-- The lists of the certificates. -/
def searched : List Word := [[0, 3, 4, 5], [1, 3, 4, 5], [3, 0, 4, 5], [3, 1, 4, 5], [3, 4, 0, 5], [3, 4, 5, 0]]

theorem searched_none : ∀ u ∈ searched, ∀ ws, ¬ Lacks ws [[0, 1, 2], u] (List.range 6) := by
  have both {a b : Bool} (h : (a && b) = true) := Bool.and_eq_true_iff.mp h
  have go {u : Word} {l : List Nat} (h : ends u l = true) (k : (decide u.Nodup && u.all (Nat.blt · 6)) = true) :=
    ends_sound h (of_decide_eq_true (both k).1) fun x hx => List.mem_range.mpr (Nat.blt_eq.mp (List.all_eq_true.mp (both k).2 x hx))
  simp only [searched, List.forall_mem_cons]
  exact ⟨go (both ends_0345_3405).1 (by decide), go (both ends_1345_3450).1 (by decide), go (both ends_3045_3145).1 (by decide),
    go (both ends_3045_3145).2 (by decide), go (both ends_0345_3405).2 (by decide), go (both ends_1345_3450).2 (by decide), nofun⟩

/-- Four fields, three of them new. -/
def far (n new : Nat) : Bool := Nat.beq n 4 && Nat.beq new 3

/-- **The names reduce all lists to these.** -/
theorem covered : ((neat 6 far).all fun r => decide r.Nodup && r.all (Nat.blt · 6) && (turns 6 r).any fun u => searched.contains u) = true := by
  decide +kernel

/-- **An absent list of three fields and one of four don't have just one field in common.** -/
theorem one_common : Only 3 4 1 [] := only_none fun ws xs p q hx h₆ hp hq op oq S lp lq e => by
  obtain ⟨ws', S'⟩ := to_renamed S hx hp hq op oq lp
  have m := renamed_neat hx hp hq op oq lp (ok := far)
    (by rw [lq, show (q.filter fun x => !decide (x ∈ p)).length = 3 by omega]; decide)
  rw [h₆] at S' m
  obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp covered _ m)
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨u, hu, h'⟩ := List.any_eq_true.mp h'
  exact reduce (by decide) (of_decide_eq_true h₁) (fun x hx => List.mem_range.mpr (Nat.blt_eq.mp (List.all_eq_true.mp h₂ x hx)))
    hu (searched_none u (List.contains_iff_mem.mp h')) ws' S'

/-! ## More common fields -/

theorem more {c : Nat} (hc : c = 2 ∨ c = 3) : Only 3 4 c [] := only_none fun ws xs p q hx h₆ hp hq op oq S lp lq e => by
  have n := no_near S hx h₆ hp hq op oq lp (f := id) fun _ _ e => e
  rw [lq] at n
  rcases hc with rfl | rfl
  · rw [show (q.filter fun x => !decide (x ∈ p)).length = 2 by omega] at n; cases n
  · rw [show (q.filter fun x => !decide (x ∈ p)).length = 1 by omega] at n; cases n

/-- **Nor just two**, by step REP150. -/
theorem two_common : Only 3 4 2 [] := more (.inl rfl)

/-- **Nor all three of the shorter list**, by step REP150. -/
theorem three_common : Only 3 4 3 [] := more (.inr rfl)

/-- **No table for six fields lacks just a list of three fields and one of four.** -/
theorem three_four {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q : List α} (hx : xs.Nodup) (h₆ : xs.length = 6)
    (hp : p.Nodup) (hq : q.Nodup) (op : ∀ x ∈ p, x ∈ xs) (oq : ∀ x ∈ q, x ∈ xs) (lp : p.length = 3) (lq : q.length = 4) :
    ¬ Lacks ws [p, q] xs := fun S => by
  have new := common_new (p := p) (q := q)
  have all : p.length + (q.filter fun x => !decide (x ∈ p)).length ≤ 6 := by
    rw [← List.length_append, ← h₆]
    refine length_le_of_nodup (List.nodup_append.mpr ⟨hp, hq.sublist List.filter_sublist, fun x h y h' e => ?_⟩) fun x h =>
      (List.mem_append.mp h).elim (op x) fun h => oq x (List.mem_filter.mp h).1
    have := (List.mem_filter.mp h').2
    rw [← e, decide_eq_true h] at this
    cases this
  have few : common p q ≤ 3 := by
    rw [← lp]
    exact length_le_of_nodup (hq.sublist List.filter_sublist) fun x h => of_decide_eq_true (List.mem_filter.mp h).2
  have go {c : Nat} (o : Only 3 4 c []) (e : common p q = c) : False := nomatch o α ws xs p q hx h₆ hp hq op oq S lp lq e
  rcases (by omega : common p q = 1 ∨ common p q = 2 ∨ common p q = 3) with e | e | e
  · exact go one_common e
  · exact go two_common e
  · exact go three_common e

/-! ## The number of lists -/

/-- The lists with four fields, by how many of them are new. -/
def groups : List (List Word) := [3, 2, 1].map fun new => neat 6 fun n k => Nat.beq n 4 && Nat.beq k new

/-- **12, 36 and 24 lists**, with one, two and three common fields, and these are all with four fields: 72. -/
theorem counted : groups.map List.length = [12, 36, 24] ∧ (neat 6 fun n _ => Nat.beq n 4).length = 72 := by decide +kernel

/-- **The twelve are six up to reading backwards**: each of the six is one of them, and without it the others don't cover all. -/
theorem classes : searched.length = 6 ∧ (searched.all fun u => (neat 6 far).contains u &&
    !(neat 6 far).all fun r => (turns 6 r).any fun v => (searched.erase u).contains v) = true := by decide +kernel

/-! ## Controls -/

/-- The search of `ends` for `0, 3, 4, 5`, but with some more bits in the mask of `0, 1, 2` and other bits in that of `0, 3, 4, 5`. -/
noncomputable def altered (more change : Nat) : Bool :=
  Full.walk (Several.forced (Full.row S₆ wordOf)) (unpack c0345) (Full.begin_ S₆ wordOf (Nat.lor (Full.mask S₆ [0, 1, 2]) more)
    (Nat.xor (Full.mask S₆ [0, 3, 4, 5]) change))

/-- The six demands that `0, 3, 4, 5` serves. Two words serve each of them. -/
def extra : List Word := (List.range 6).map fun m => m :: without m [0, 3, 4, 5]

/-- **One count is wrong**: if three words serve one of these demands, the certificate for `0, 3, 4, 5` proves nothing. -/
theorem one_more : (extra.all fun d => !altered (bit (code S₆ d)) 0) = true := by decide +kernel

/-- Nor if only one word does. -/
theorem one_fewer : (extra.all fun d => !altered 0 (bit (code S₆ d))) = true := by decide +kernel

/-- **Another list** isn't refuted by it, and without its last step it refutes nothing. -/
theorem not_other : ends [0, 3, 5, 4] c0345 = false ∧ ends [3, 0, 4, 5] c0345 = false ∧ ends [0, 3, 4, 5] c0345.dropLast = false := by
  decide +kernel

/-- **Five fields are too few for `two_common`**, by step REP150: a table that lacks `0, 1, 2` and `0, 2, 3, 4`. -/
theorem five_fields : ∃ ws, Lacks ws [[0, 1, 2], [0, 2, 3, 4]] (List.range 5) := ⟨_, REP150.five_possible.2⟩

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Full.ones_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Full.ones_bit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Full.load_cons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Full.load_cons
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Full.branch_old' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Full.branch_old
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Full.branch_new' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Full.branch_new
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Full.own_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Full.own_bit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Full.ask_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Full.ask_bit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Full.mask_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Full.mask_lt
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Full.load_serving' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Full.load_serving
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Full.most' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Full.most
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Full.add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Full.add
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Full.kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Full.kept
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Full.step_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Full.step_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Full.walk_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Full.walk_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Full.refutes_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Full.refutes_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.REP192.rename' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.REP192.rename
/-- info: 'Cleap.Trace.Obs.FieldsEnv.REP192.common_new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.REP192.common_new
/-- info: 'Cleap.Trace.Obs.FieldsEnv.REP192.only_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.REP192.only_none
/-- info: 'Cleap.Tests.REP192.fine' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP192.fine
/-- info: 'Cleap.Tests.REP192.words_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP192.words_at
/-- info: 'Cleap.Tests.REP192.ends_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP192.ends_sound
/-- info: 'Cleap.Tests.REP192.ends_0345_3405' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP192.ends_0345_3405
/-- info: 'Cleap.Tests.REP192.ends_1345_3450' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP192.ends_1345_3450
/-- info: 'Cleap.Tests.REP192.ends_3045_3145' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP192.ends_3045_3145
/-- info: 'Cleap.Tests.REP192.searched_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP192.searched_none
/-- info: 'Cleap.Tests.REP192.covered' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP192.covered
/-- info: 'Cleap.Tests.REP192.one_common' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP192.one_common
/-- info: 'Cleap.Tests.REP192.more' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP192.more
/-- info: 'Cleap.Tests.REP192.two_common' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP192.two_common
/-- info: 'Cleap.Tests.REP192.three_common' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP192.three_common
/-- info: 'Cleap.Tests.REP192.three_four' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP192.three_four
/-- info: 'Cleap.Tests.REP192.counted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP192.counted
/-- info: 'Cleap.Tests.REP192.classes' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP192.classes
/-- info: 'Cleap.Tests.REP192.one_more' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP192.one_more
/-- info: 'Cleap.Tests.REP192.one_fewer' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP192.one_fewer
/-- info: 'Cleap.Tests.REP192.not_other' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP192.not_other
/-- info: 'Cleap.Tests.REP192.five_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP192.five_fields

end Cleap.Tests.REP192
