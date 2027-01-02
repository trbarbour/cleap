import Cleap.Tests.REP150Six
import Cleap.Tests.REP206Search

/-!
# Cleap.Tests.REP206Five: a field that two absent lists lack, with four fields and with these and one more (step REP206)

doc/TASK-LEAN-AFTER-1635.md (#1702), "REP206"; results in doc/reports/REPORT-REP206.md. A table for six fields lacks just `p` with four fields and
`q` with five, and `q` has all fields of `p`.

* **`four_common`**: then `q` is one of eight lists in the names that `p` gives. The searches of `REP206Search` refute the others.
* **`possible`**: each of the eight has a table, so **`sharp`**: no more can be excluded. **`seven`**: the use for seven fields.
* **`shorter`**: `q` without its additional field is never `p`, but one of eight other orders. **`longer`**: `p` in the names that `q` gives.
  **`at_end`**: if the additional field is at an end of `q`, then `q` determines `p`. **`not_determined`**: else it doesn't.
* Controls: `counted`, `without_one`, `backwards`, `itself`, `wrong_step`, `wrong_list`, `wrong_lesson`.
-/

namespace Cleap.Tests.REP206

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Reuse Open Two
open Absent (Word pos pos_inj pos_list)
open REP150 (words lacksAll lacksAll_iff)
open REP205 (course turn lacks_turn turn_turn)

attribute [-instance] Fin.instLinearOrderPackage

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## Which lists fit -/

/-- The lists that are left, in the names that `p` gives. -/
def survivors : List Word := [[0, 1, 4, 3, 2], [1, 0, 4, 2, 3], [0, 2, 3, 4, 1], [2, 4, 0, 1, 3], [0, 4, 3, 2, 1], [2, 1, 0, 4, 3], [1, 2, 3, 0, 4],
  [4, 3, 0, 1, 2]]

/-- **An absent list of four fields, and one with these and another field**: the second one is one of eight. -/
theorem four_common : Only 4 5 4 survivors := only_of (by decide) (by decide +kernel) searched_none

/-! ## Each of them is there -/

/-- A table for every second one of them, as the bits of its words. -/
def models : List (Word × Nat) := [
  ([0, 1, 4, 3, 2], 0x1095009500150001001482148014000000082004c002080000810218830880402042050851015100901108950800800020105110500050000008200442000800201021400950891000280480108950814080400528420010011014229428002800888400100004002104a0090000a5088402104480291094208101020431100800806012821281088100304280028082800000c224010084a0020c405200204a108a0400208012a1122000800a08620c220100c00a000a220a0000200100010088408005100810018805285000240049148a0000008a212a20288002a0080000452005004004001004210080410088021081a20a9),
  ([0, 2, 3, 4, 1], 0x508100802500528511004400008012a108800100804009508840025003000318a044000a008200008014091408000400a84401100002004a842200040201002542210009400c000c628110002802080002000005280a0011015045029405000880ac001000101012882620100010a500a5024080008008400404000014a02800440541140a5014002202aa1000100080045228804000429402940902000200210010100000a002a202a2028009500151015101104000402200220a88200020008051054410001000400044400004405440528005002a202a20294002a0080008452008015004000409460400c402000214a114a05),
  ([0, 4, 3, 2, 1], 0x10950095001400010214046000a00000010a010a800a00000085008541084000104281094184418090850821080508000008501180028000000428042a002800000214021504210000114881488210820a80041101510140001400a880a880a0000a00a000a010a0000500500052212000025100a1005280528500104405440500005002a202a2028000220c000c00844000010600060508800009440284014a014a140041101510140001400a880a880a00008830003002110000100500050085400005100a1005280528500004108c004c00880022212a202a2002a008000808440800500400040215020028020002010a82109),
  ([1, 2, 3, 0, 4], 0x1108440844204420100002210209020800000280090481040000014005440482000000a002a202a202010ac10ac00ac004800008840824082000000a00241204100000050015101208000002800a880a880804291095101510090000884a880a880480002800104840014000140022122000a0000a00052805281010a44254405440240002212a202a201200004000a208a10000005000884880028000280014a014a0404291095101510090000884a880a880480001000288228400000080008a0d42000000a00052805281010a44254405440240002212a202a201200004000a110a1000000200082035080000010004101c10a9)]

theorem models_good : (models.all fun m => lacksAll m.2 6 [[0, 1, 2, 3], m.1]) = true := by decide +kernel

/-- **Each of the eight has a table.** The other four are the first ones read backwards. -/
theorem possible : ∀ u ∈ survivors, ∃ ws, Lacks ws [[0, 1, 2, 3], u] (List.range 6) := by
  have go : ∀ u ∈ models.map (·.1), ∃ ws, Lacks ws [[0, 1, 2, 3], u] (List.range 6) := fun _ h => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp h
    exact ⟨_, lacksAll_iff (List.all_eq_true.mp models_good m hm)⟩
  intro u hu
  rcases (by decide : ∀ u ∈ survivors, u ∈ models.map (·.1) ∨ turn 2 u ∈ models.map (·.1)) u hu with h | h
  · exact go u h
  · obtain ⟨ws, S⟩ := go _ h
    have := lacks_turn (t := 2) (by decide) S
    rw [turn_turn (by decide)] at this
    exact ⟨_, this⟩

/-- **Nothing more can be excluded**: whatever lists fit, these eight are among them. -/
theorem sharp {qs : List Word} (h : Only 4 5 4 qs) : ∀ u ∈ survivors, u ∈ qs := fun u hu => by
  obtain ⟨ws, S⟩ := possible u hu
  have ⟨n, o, l, c, e⟩ := (by decide : ∀ u ∈ survivors, u.Nodup ∧ (∀ x ∈ u, x ∈ List.range 6) ∧ u.length = 5 ∧
    common [0, 1, 2, 3] u = 4 ∧ label [0, 1, 2, 3] u = u) u hu
  have := h Nat ws (List.range 6) [0, 1, 2, 3] u (Absent.range_nodup 6) rfl (by decide) n (by decide) o S rfl l c
  rwa [e] at this

/-! ## Seven fields -/

section
variable {α : Type} [DecidableEq α] {ws rs : List (List α)} {xs p q : List α}

/-- **A field that just two of the absent lists lack**, in a table for seven fields: if these have four fields and five, and the second has
all fields of the first, it is one of the eight. -/
theorem seven (E : Rest.Lists.Extras ws xs rs) (hn : xs.Nodup) (h₇ : xs.length = 7) (ne : ∀ r ∈ rs, r ≠ []) {x : α}
    (hx : x ∈ xs) (h : Rest.left x rs = [p, q]) (lp : p.length = 4) (lq : q.length = 5) (c : common p q = 4) : label p q ∈ survivors := by
  have mp : p ∈ Rest.left x rs := h ▸ .head _
  have mq : q ∈ Rest.left x rs := h ▸ .tail _ (.head _)
  have over {r : List α} (h : r ∈ Rest.left x rs) : ∀ y ∈ r, y ∈ without x xs := fun y hy =>
    mem_without.mpr ⟨(E.clean r (Rest.mem_left.mp h).1).2 y hy, fun e => (Rest.mem_left.mp h).2 (e ▸ hy)⟩
  exact four_common α _ (without x xs) p q (hn.sublist List.filter_sublist) (Nat.succ.inj ((without_length hn hx).trans h₇))
    (E.clean p (Rest.mem_left.mp mp).1).1 (E.clean q (Rest.mem_left.mp mq).1).1 (over mp) (over mq) (face E hn ne h) lp lq c

end

/-! ## The field that only the longer list has -/

section
variable {α : Type} [DecidableEq α] {xs p q : List α}

/-- The names that `label` gives: `p` gets `0, 1, …`, and two fields never get the same. -/
theorem names (hp : p.Nodup) : ∃ f : α → Nat, (∀ x ∈ p ++ q, ∀ y ∈ p ++ q, f x = f y → x = y) ∧ p.map f = List.range p.length ∧
    q.map f = label p q := by
  have mem : ∀ x ∈ p ++ q, x ∈ p ++ q.filter fun y => !decide (y ∈ p) := fun x h => by
    by_cases c : x ∈ p
    · exact List.mem_append_left _ c
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨(List.mem_append.mp h).resolve_left c, by rw [decide_eq_false c]; rfl⟩)
  refine ⟨(pos · (p ++ q.filter fun y => !decide (y ∈ p))), fun x hx y hy e => pos_inj (mem x hx) (mem y hy) e, ?_, rfl⟩
  exact (List.map_congr_left fun x hx => (pos_append _ hx).trans (Nat.zero_add _).symm).trans ((pos_list hp).trans List.range_eq_range'.symm)

/-- **`q` without what `p` doesn't have**, in the names that `p` gives. -/
theorem shorter_label (hp : p.Nodup) :
    label p (q.filter fun x => decide (x ∈ p)) = label (List.range p.length) ((label p q).filter fun x => decide (x ∈ List.range p.length)) := by
  obtain ⟨f, inj, ep, eq⟩ := names (q := q) hp
  have hl : ∀ x ∈ p, x ∈ p ++ q := fun x h => List.mem_append_left _ h
  have hr : ∀ x ∈ q, x ∈ p ++ q := fun x h => List.mem_append_right _ h
  rw [← ep, ← eq, List.filter_map, ← label_map inj hl fun x h => hr x (List.mem_filter.mp h).1]
  exact congrArg (fun l => label (p.map f) (List.map f l)) (List.filter_congr fun x hx => decide_eq_decide.mpr (mem_map_on inj hl (hr x hx)).symm)

/-- **`p` in the names that `q` gives.** -/
theorem longer_label (hp : p.Nodup) : label q p = label (label p q) (List.range p.length) := by
  obtain ⟨f, inj, ep, eq⟩ := names (q := q) hp
  rw [← ep, ← eq]
  exact (label_map inj (fun x h => List.mem_append_right _ h) fun x h => List.mem_append_left _ h).symm

end

/-- The eight without the additional field. -/
def shorts : List Word := [[0, 1, 3, 2], [1, 0, 2, 3], [0, 2, 3, 1], [2, 0, 1, 3], [0, 3, 2, 1], [2, 1, 0, 3], [1, 2, 3, 0], [3, 0, 1, 2]]

/-- `0, 1, 2, 3` in the names that each of the eight gives. The number is the place of the additional field. -/
def backs : List (Nat × Word) := [(2, [0, 1, 4, 3]), (2, [1, 0, 3, 4]), (3, [0, 4, 1, 2]), (1, [2, 3, 0, 4]), (1, [0, 4, 3, 2]), (3, [2, 1, 0, 4]),
  (4, [3, 0, 1, 2]), (0, [2, 3, 4, 1])]

theorem shorts_right : survivors.map (fun u => label (List.range 4) (u.filter fun x => decide (x ∈ List.range 4))) = shorts ∧
    survivors.map (fun u => (pos 4 u, label u (List.range 4))) = backs := by decide +kernel

section
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q : List α}

/-- **Without its additional field, `q` isn't `p`**, but one of eight other orders of the same fields. -/
theorem shorter (S : Lacks ws [p, q] xs) (hx : xs.Nodup) (h₆ : xs.length = 6) (hp : p.Nodup) (hq : q.Nodup) (op : ∀ x ∈ p, x ∈ xs)
    (oq : ∀ x ∈ q, x ∈ xs) (lp : p.length = 4) (lq : q.length = 5) (c : common p q = 4) :
    label p (q.filter fun x => decide (x ∈ p)) ∈ shorts ∧ (q.filter fun x => decide (x ∈ p)) ≠ p := by
  have m := four_common α ws xs p q hx h₆ hp hq op oq S lp lq c
  have h : label p (q.filter fun x => decide (x ∈ p)) ∈ shorts := by
    rw [shorter_label hp, lp, ← shorts_right.1]
    exact List.mem_map.mpr ⟨_, m, rfl⟩
  refine ⟨h, fun e => ?_⟩
  rw [e] at h
  have own : label p p = List.range 4 := by
    obtain ⟨f, _, ep, eq⟩ := names (q := p) hp
    rw [← eq, ep, lp]
  rw [own] at h
  exact absurd h (by decide)

/-- **The other way**: the place in `q` of the field that `p` lacks leaves one or two orders for `p`. -/
theorem longer (S : Lacks ws [p, q] xs) (hx : xs.Nodup) (h₆ : xs.length = 6) (hp : p.Nodup) (hq : q.Nodup) (op : ∀ x ∈ p, x ∈ xs)
    (oq : ∀ x ∈ q, x ∈ xs) (lp : p.length = 4) (lq : q.length = 5) (c : common p q = 4) : ∃ k, (k, label q p) ∈ backs := by
  have m := four_common α ws xs p q hx h₆ hp hq op oq S lp lq c
  rw [longer_label hp, lp, ← shorts_right.2]
  exact ⟨_, List.mem_map.mpr ⟨_, m, rfl⟩⟩

end

/-- The orders that are left for `p` if `q` is `0, 1, 2, 3, 4` and `p` lacks the field `k`. -/
def left (k : Nat) : List Word := (backs.filter fun b => Nat.beq b.1 k).map (·.2)

/-- **One order if the additional field is at an end of `q`**, and two if it isn't. -/
theorem at_end : (List.range 5).map left = [[[2, 3, 4, 1]], [[2, 3, 0, 4], [0, 4, 3, 2]], [[0, 1, 4, 3], [1, 0, 3, 4]], [[0, 4, 1, 2], [2, 1, 0, 4]],
    [[3, 0, 1, 2]]] ∧ (backs.all fun b => !b.2.contains b.1) = true := by decide

/-- **The longer list doesn't determine the shorter one**: two tables lack the same `q`, and another list each with the same four fields of `q`. -/
theorem not_determined : ∃ ws ws', Lacks ws [[0, 1, 4, 3], [0, 1, 2, 3, 4]] (List.range 6) ∧ Lacks ws' [[1, 0, 3, 4], [0, 1, 2, 3, 4]] (List.range 6) := by
  have go {u : Word} (hu : u ∈ survivors) (g : List Nat) (hg : (∀ x ∈ g, x ∈ List.range 6) ∧ ∀ x ∈ List.range 6, x ∈ g) (n : g.Nodup) (l : g.length = 6) :
      ∃ ws, Lacks ws [[0, 1, 2, 3].map (g.getD · 0), u.map (g.getD · 0)] (List.range 6) := by
    obtain ⟨ws, S⟩ := possible u hu
    have small : ∀ u ∈ survivors, ∀ x ∈ u, x ∈ List.range 6 := by decide
    have get : (List.range 6).map (g.getD · 0) = g := by
      refine List.ext_getElem (by rw [List.length_map, List.length_range, l]) fun i h₁ h₂ => ?_
      rw [List.getElem_map, List.getElem_range, ← List.getElem_eq_getD (h := h₂)]
    refine ⟨_, (S.rename (f := (g.getD · 0)) (fun i hi j hj k => ?_)
      (List.forall_mem_cons.mpr ⟨by decide, List.forall_mem_singleton.mpr (small u hu)⟩)).congr fun x => by rw [get]; exact ⟨hg.1 x, hg.2 x⟩⟩
    have hi : i < g.length := l ▸ List.mem_range.mp hi
    have hj : j < g.length := l ▸ List.mem_range.mp hj
    rw [← List.getElem_eq_getD (h := hi), ← List.getElem_eq_getD (h := hj)] at k
    exact n.getElem_inj.mp k
  obtain ⟨ws, S⟩ := go (u := [0, 1, 4, 3, 2]) (by decide) [0, 1, 4, 3, 2, 5] (by decide) (by decide) rfl
  obtain ⟨ws', S'⟩ := go (u := [1, 0, 4, 2, 3]) (by decide) [1, 0, 3, 4, 2, 5] (by decide) (by decide) rfl
  exact ⟨ws, ws', S, S'⟩

/-! ## Controls -/

/-- **120 lists.** Reading backwards leaves 64 classes, and the searches are for 60 of them. -/
theorem counted : (cases 4 5 4).length = 120 ∧ searched.length = 60 ∧
    ((cases 4 5 4).filter fun u => (Two.turns 4 u).any fun v => searched.any (Absent.same v)).length = 112 := by decide +kernel

/-- **Each search is needed**: its list isn't one of the eight, and none of the other searches is for it or for it read backwards. -/
theorem without_one : (searched.all fun u => !survivors.any (Absent.same u) && !(Two.turns 4 u).any fun v => (searched.erase u).any (Absent.same v)) =
    true := by decide +kernel

/-- **The eight aren't covered.** Each turns into another one of them if it is read backwards. Of all 120 lists, eight turn into themselves. -/
theorem backwards : covered 4 5 4 [] searched = false ∧ (survivors.all fun u => (turn 2 u ∈ survivors) && !Absent.same (turn 2 u) u) = true ∧
    ((cases 4 5 4).filter fun u => Absent.same (turn 2 u) u).length = 8 := by decide +kernel

/-- **The simplest guess is wrong everywhere**: with the additional field put into `p` at any place, without another change, there is no table. -/
theorem itself : ∀ u ∈ [[4, 0, 1, 2, 3], [0, 4, 1, 2, 3], [0, 1, 4, 2, 3], [0, 1, 2, 4, 3], [0, 1, 2, 3, 4]], ¬ ∃ ws, Lacks ws [[0, 1, 2, 3], u]
    (List.range 6) := fun u hu ⟨ws, S⟩ => by
  have ⟨n, o, l, c, e⟩ := (by decide : ∀ u ∈ [[4, 0, 1, 2, 3], [0, 4, 1, 2, 3], [0, 1, 4, 2, 3], [0, 1, 2, 4, 3], [0, 1, 2, 3, 4]], u.Nodup ∧
    (∀ x ∈ u, x ∈ List.range 6) ∧ u.length = 5 ∧ common [0, 1, 2, 3] u = 4 ∧ (u.filter fun x => decide (x ∈ [0, 1, 2, 3])) = [0, 1, 2, 3]) u hu
  exact (shorter S (Absent.range_nodup 6) rfl (by decide) n (by decide) o rfl l c).2 e

/-- A lesson alone: five words, one list and four steps. It is one of `REP206Lessons`. -/
def few : List Nat := [10, 362, 792, 1307, 1540]
def its : List Nat := [678]
def four : List Nat := [1768, 932, 2618, 736]

/-- The kernel's check of a lesson by itself, with the lists as one number. -/
noncomputable def alone (ws qs steps : List Nat) : Bool :=
  (course (fun _ => (ws ++ 0 :: qs ++ [0]).foldr (fun d n => n * 2048 + d) 1) fun _ => Shared.together qs).teach 0 1 steps

/-- **A certificate without one of its steps is refused**, and so is one without the words of the lesson. -/
theorem wrong_step : alone few its four = true ∧ ((List.range 4).all fun i => !alone few its (four.eraseIdx i)) = true ∧
    alone [] its four = false := by decide +kernel

/-- **Nor does it take in a list with which the words can stand**, here one of the eight. -/
theorem wrong_list : alone few (code REP150.S₆ [0, 1, 4, 3, 2] :: its) four = false := by decide +kernel

/-- **A lesson can't use itself.** An odd number is the use of a lesson, here of the first one. -/
theorem wrong_lesson : alone few its [1] = false := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP206.sets_' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP206.sets_
/-- info: 'Cleap.Tests.REP206.all_told' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP206.all_told
/-- info: 'Cleap.Tests.REP206.roots_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP206.roots_right
/-- info: 'Cleap.Tests.REP206.searched_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP206.searched_none
/-- info: 'Cleap.Tests.REP206.four_common' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP206.four_common
/-- info: 'Cleap.Tests.REP206.models_good' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP206.models_good
/-- info: 'Cleap.Tests.REP206.possible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP206.possible
/-- info: 'Cleap.Tests.REP206.sharp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP206.sharp
/-- info: 'Cleap.Tests.REP206.seven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP206.seven
/-- info: 'Cleap.Tests.REP206.names' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP206.names
/-- info: 'Cleap.Tests.REP206.shorter_label' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP206.shorter_label
/-- info: 'Cleap.Tests.REP206.longer_label' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP206.longer_label
/-- info: 'Cleap.Tests.REP206.shorts_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP206.shorts_right
/-- info: 'Cleap.Tests.REP206.shorter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP206.shorter
/-- info: 'Cleap.Tests.REP206.longer' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP206.longer
/-- info: 'Cleap.Tests.REP206.at_end' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP206.at_end
/-- info: 'Cleap.Tests.REP206.not_determined' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP206.not_determined
/-- info: 'Cleap.Tests.REP206.counted' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP206.counted
/-- info: 'Cleap.Tests.REP206.without_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP206.without_one
/-- info: 'Cleap.Tests.REP206.backwards' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP206.backwards
/-- info: 'Cleap.Tests.REP206.itself' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP206.itself
/-- info: 'Cleap.Tests.REP206.wrong_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP206.wrong_step
/-- info: 'Cleap.Tests.REP206.wrong_list' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP206.wrong_list
/-- info: 'Cleap.Tests.REP206.wrong_lesson' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP206.wrong_lesson

end Cleap.Tests.REP206
