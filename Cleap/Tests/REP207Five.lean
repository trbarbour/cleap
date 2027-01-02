import Cleap.Tests.REP207Search
import Cleap.Tests.REP207Orders

/-!
# Cleap.Tests.REP207Five: a field that two absent lists of five fields lack (step REP207)

doc/TASK-LEAN-AFTER-1635.md (#1702), "REP207"; results in doc/reports/REPORT-REP207.md. A table for six fields lacks just `p` and `q`, and both
have the same five fields.

* **`five_shared`**: then `q` is one of 14 lists in the names that `p` gives. **`sharp`**: each of these has a table, so no more can be excluded.
  **`exactly`**: both in one statement, for the 120 orders.
* **`words_differ`**: `p` and `q` have the same fields, but they aren't the same list. **`never_thrice`**: even without one field they differ.
* **`moved`**: other names for the fields change neither the order nor what is possible. `moved_table` is a table with other names.
* **`seven`**: in seven fields: if just two of the absent lists lack a field, and both lack another one, one list is one of the 14 in the names of
  the other.
* Controls: `split`: 14 of 120 orders and 5 of 45 classes are possible, and no two searches are about one class. `needs_refutation`.
  `not_covered`: no possible order is refuted. `five_fields`: with five fields one more order is possible. `wrong_step`, `wrong_list`: what the
  kernel refuses.
-/

namespace Cleap.Tests.REP207

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Reuse Open Two
open Absent (Word)
open REP150 (words lacksAll lacksAll_iff)

attribute [-instance] Fin.instLinearOrderPackage

set_option Elab.async false
set_option maxRecDepth 100000

/-- **Two absent lists with the same five fields**: 14 orders are left. -/
theorem five_shared : Only 5 5 5 survivors := only_of (by decide) (by decide +kernel) searched_none

/-- **Which orders there are**: of the 120, just the 14 have a table. -/
theorem exactly {r : Word} (hr : r ∈ orders) : Has r ↔ r ∈ survivors := by
  refine ⟨fun ⟨ws, S⟩ => ?_, possible r⟩
  have ok : (orders.all fun r => decide (r.Nodup ∧ r.length = 5 ∧ common (List.range 5) r = 5) && r.all (Nat.blt · 6) &&
      Absent.same (label (List.range 5) r) r) = true := by decide +kernel
  obtain ⟨h, e⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok r hr)
  obtain ⟨h, b⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hn, l, c⟩ := of_decide_eq_true h
  exact Absent.same_iff.mp e ▸ five_shared Nat ws (List.range 6) (List.range 5) r (Absent.range_nodup 6) rfl (Absent.range_nodup 5) hn
    (by decide) (fun x hx => List.mem_range.mpr (Nat.blt_eq.mp (List.all_eq_true.mp b x hx))) S rfl l c

/-- **Nothing more can be excluded**: lists that fit have all 14. -/
theorem sharp {qs : List Word} (h : Only 5 5 5 qs) : ∀ r ∈ survivors, r ∈ qs := fun r hr => by
  have ok : (survivors.all fun r => decide (r.Nodup ∧ r.length = 5 ∧ common (List.range 5) r = 5) && r.all (Nat.blt · 6) &&
      Absent.same (label (List.range 5) r) r) = true := by decide +kernel
  obtain ⟨a, e⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok r hr)
  obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp a
  obtain ⟨hn, l, c⟩ := of_decide_eq_true a
  obtain ⟨ws, S⟩ := possible r hr
  exact Absent.same_iff.mp e ▸ h Nat ws (List.range 6) (List.range 5) r (Absent.range_nodup 6) rfl (Absent.range_nodup 5) hn
    (by decide) (fun x hx => List.mem_range.mpr (Nat.blt_eq.mp (List.all_eq_true.mp b x hx))) S rfl l c

/-! ## The same fields and the same list -/

section
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q : List α}

/-- **Two lists with five fields don't have the same fields in the same order.** Other orders of the same fields are possible. -/
theorem words_differ (S : Lacks ws [p, q] xs) (hx : xs.Nodup) (h₆ : xs.length = 6) (hp : p.Nodup) (op : ∀ x ∈ p, x ∈ xs)
    (lp : p.length = 5) : p ≠ q := by
  rintro rfl
  have c : common p p = 5 := lp ▸ congrArg List.length (List.filter_eq_self.mpr fun x h => decide_eq_true h)
  have m := five_shared α ws xs p p hx h₆ hp hp op op S lp lp c
  rw [(same_word hp (fun _ h => h) rfl).mpr rfl, lp] at m
  exact absurd m (by decide)
end

/-- **No two of these lists become the same when one field is taken away**, so no list without a field comes from three tails. -/
theorem never_thrice : (survivors.all fun r => (List.range 5).all fun m => !Absent.same (without m (List.range 5)) (without m r)) = true := by
  decide +kernel

/-! ## Other names -/

section
variable {α β : Type} [DecidableEq α] [DecidableEq β] {ws : List (List α)} {xs p q : List α} {f : α → β}

/-- **Other names for the fields** give a table that lacks the lists with these names, and the order of `q` in `p` stays. -/
theorem moved (S : Lacks ws [p, q] xs) (hf : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) (op : ∀ x ∈ p, x ∈ xs) (oq : ∀ x ∈ q, x ∈ xs) :
    Lacks (ws.map (List.map f)) [p.map f, q.map f] (xs.map f) ∧ label (p.map f) (q.map f) = label p q :=
  ⟨S.rename hf fun _ hg => (List.mem_cons.mp hg).elim (fun e => e ▸ op) fun hg => List.mem_singleton.mp hg ▸ oq, label_map hf op oq⟩
end

/-- Other names: `0` to `3`, `3` to `5`, `5` to `0`, and `1` and `4` change places. Just `2` keeps its name. -/
def names (x : Nat) : Nat := [3, 4, 2, 5, 1, 0].getD x x

/-- **A table with these names.** It lacks `3, 4, 2, 5, 1` and `4, 3, 5, 1, 2`, so the field that both lists lack is `0` now. -/
theorem moved_table : ∃ ws, Lacks ws [[3, 4, 2, 5, 1], [4, 3, 5, 1, 2]] [3, 4, 2, 5, 1, 0] ∧
    label [3, 4, 2, 5, 1] [4, 3, 5, 1, 2] = [1, 0, 3, 4, 2] := by
  obtain ⟨_, S⟩ := possible [1, 0, 3, 4, 2] (by decide)
  exact ⟨_, moved (f := names) S (by decide) (by decide) (by decide)⟩

/-- **With these names there is no table either** if there was none: `3, 4, 2, 5, 1` and `3, 4, 2, 1, 5` differ in the last two places only. -/
theorem moved_refuted (ws : List Word) : ¬ Lacks ws [[3, 4, 2, 5, 1], [3, 4, 2, 1, 5]] (List.range 6) := fun S =>
  absurd (five_shared Nat ws _ _ _ (Absent.range_nodup 6) rfl (by decide) (by decide) (by decide) (by decide) S rfl rfl rfl) (by decide)

/-! ## Seven fields -/

/-- **Seven fields**, with any absent lists: if just two of them lack a field and both have the same five fields, they don't have them in the same
order, and one is one of the 14 in the names that the other gives. -/
theorem seven {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs p q : List α} (E : Rest.Lists.Extras ws xs rs) (hn : xs.Nodup)
    (h₇ : xs.length = 7) (ne : ∀ r ∈ rs, r ≠ []) {x : α} (hx : x ∈ xs) (h : Rest.left x rs = [p, q]) (lp : p.length = 5)
    (lq : q.length = 5) (c : common p q = 5) : label p q ∈ survivors ∧ p ≠ q := by
  have mp : p ∈ Rest.left x rs := h ▸ .head _
  have mq : q ∈ Rest.left x rs := h ▸ .tail _ (.head _)
  have over {r : List α} (h : r ∈ Rest.left x rs) : ∀ y ∈ r, y ∈ without x xs := fun y hy =>
    mem_without.mpr ⟨(E.clean r (Rest.mem_left.mp h).1).2 y hy, fun e => (Rest.mem_left.mp h).2 (e ▸ hy)⟩
  have n := hn.sublist (List.filter_sublist : (without x xs).Sublist xs)
  have l := Nat.succ.inj ((without_length hn hx).trans h₇)
  have S := face E hn ne h
  have np := (E.clean p (Rest.mem_left.mp mp).1).1
  exact ⟨five_shared α _ (without x xs) p q n l np (E.clean q (Rest.mem_left.mp mq).1).1 (over mp) (over mq) S lp lq c,
    words_differ S n l np (over mp) lp⟩

/-! ## Controls -/

/-- **How the 120 orders divide**: 14 are possible, in 5 classes, and the searches are about one order of each of the other 40. -/
theorem split : survivors.length = 14 ∧ searched.length = 40 ∧ (searched.all orders.contains) = true ∧
    (searched.all fun u => Nat.beq (searched.filter fun t => (Two.turns 5 u).contains t).length 1) = true ∧
    (searched.all fun u => (Two.turns 5 u).all fun t => !survivors.contains t) = true := by decide +kernel

/-- **Each refutation is needed**: without the one for the list itself the orders aren't covered. -/
theorem needs_refutation : (searched.all fun u => !covered 5 5 5 survivors (searched.erase u)) = true := by decide +kernel

/-- **The possible orders aren't covered**, whichever of them is left out. -/
theorem not_covered : (survivors.all fun u => !covered 5 5 5 (survivors.erase u) searched) = true := by decide +kernel

/-- **With five fields** the two lists can have the same fields in the order `0, 4, 3, 2, 1`, so the number of fields matters. -/
theorem five_fields : Lacks (words 0x20001000202000000040080010100000000000000428000000000000002400000000000000000000000000800042000000008000804080000000400000204000000020000000800000000000000000000000000200010800000080010000050000000100000081000000008000000200000000000000000000000020002008000000020004000014000001000010000a00000002000000080000000000000000000000108000802000000010000080005000000800040000280000002002000205) [List.range 5, [0, 4, 3, 2, 1]] (List.range 5) ∧
    [0, 4, 3, 2, 1] ∉ survivors :=
  ⟨lacksAll_iff (by decide +kernel), by decide⟩

/-- A lesson alone: five words, one order and four steps. It is one of `REP207Lessons`. -/
def few : List Nat := [671, 982, 1198, 1306, 1374]
def its : List Nat := [1395]
def four : List Nat := [1712, 400, 410, 464]

/-- The kernel's check of a lesson by itself, with the orders as one number. -/
noncomputable def alone (ws qs steps : List Nat) : Bool :=
  (course (fun _ => (ws ++ 0 :: qs).foldr (fun d n => n * 2048 + d) 1) fun _ => Open.Shared.together qs).teach 0 1 steps

/-- **A certificate without one of its steps is refused.** -/
theorem wrong_step : alone few its four = true ∧ ((List.range 4).all fun i => !alone few its (four.eraseIdx i)) = true := by decide +kernel

/-- **So is one that takes in `0, 2, 1, 4, 3`**: a table without this order has the five words. Without the words it is refused too. -/
theorem wrong_list : alone few (code REP150.S₆ [0, 2, 1, 4, 3] :: its) four = false ∧ alone [] its four = false := by decide +kernel

end Cleap.Tests.REP207

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP207.exchange' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP207.exchange
/-- info: 'Cleap.Tests.REP207.same_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP207.same_word
/-- info: 'Cleap.Tests.REP207.inverse_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP207.inverse_right
/-- info: 'Cleap.Tests.REP207.backwards_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP207.backwards_right
/-- info: 'Cleap.Tests.REP207.counted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP207.counted
/-- info: 'Cleap.Tests.REP207.Has.turn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP207.Has.turn
/-- info: 'Cleap.Tests.REP207.possible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP207.possible
/-- info: 'Cleap.Tests.REP207.survivors_closed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP207.survivors_closed
/-- info: 'Cleap.Tests.REP207.lacks_flip' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP207.lacks_flip
/-- info: 'Cleap.Tests.REP207.turns' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP207.turns
/-- info: 'Cleap.Tests.REP207.more' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP207.more
/-- info: 'Cleap.Tests.REP207.all_told' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP207.all_told
/-- info: 'Cleap.Tests.REP207.searched_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP207.searched_none
/-- info: 'Cleap.Tests.REP207.five_shared' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP207.five_shared
/-- info: 'Cleap.Tests.REP207.exactly' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP207.exactly
/-- info: 'Cleap.Tests.REP207.sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP207.sharp
/-- info: 'Cleap.Tests.REP207.words_differ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP207.words_differ
/-- info: 'Cleap.Tests.REP207.never_thrice' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP207.never_thrice
/-- info: 'Cleap.Tests.REP207.moved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP207.moved
/-- info: 'Cleap.Tests.REP207.moved_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP207.moved_table
/-- info: 'Cleap.Tests.REP207.moved_refuted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP207.moved_refuted
/-- info: 'Cleap.Tests.REP207.seven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP207.seven
/-- info: 'Cleap.Tests.REP207.split' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP207.split
/-- info: 'Cleap.Tests.REP207.needs_refutation' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP207.needs_refutation
/-- info: 'Cleap.Tests.REP207.not_covered' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP207.not_covered
/-- info: 'Cleap.Tests.REP207.five_fields' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP207.five_fields
/-- info: 'Cleap.Tests.REP207.wrong_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP207.wrong_step
/-- info: 'Cleap.Tests.REP207.wrong_list' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP207.wrong_list
