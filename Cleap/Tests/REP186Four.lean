import Cleap.Tests.REP185ANone
import Cleap.Tests.REP186Sound
import Cleap.Tests.REP186Joined

/-!
# Cleap.Tests.REP186Four: four absent lists leave two crowded fields (step REP186)

doc/trace/REP186.md; results in doc/reports/REPORT-REP186.md. A field is crowded if two or more of the four lists lack it.

* **`two_crowded`**: a table for seven fields that lacks four lists has two crowded fields at least.
* **`remains`**: so 17,064 patterns are left of step REP175A's 18,294 (`patterns`, `countLeft`), and the case without four words that
  give the spare ones.
-/

namespace Cleap.Tests.REP186

open Cleap.Trace.Obs.FieldsEnv Rest.Lists
open Cleap.Trace.Obs.FieldsEnv.Rest (left mem_left)
open Absent (Word pos)

set_option Elab.async false
set_option maxRecDepth 100000

section
variable {β : Type} [DecidableEq β] {α : Type} [DecidableEq α] {ws : List (List α)} {xs : List α} {rs : List (List α)}

/-- Other names for the fields: as many lists lack a field as before. -/
theorem left_names {f : α → β} (hf : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) (o : ∀ r ∈ rs, ∀ y ∈ r, y ∈ xs) {g : List α → List β}
    (hg : ∀ r y, y ∈ g r ↔ ∃ x ∈ r, f x = y) {x : α} (hx : x ∈ xs) : (left (f x) (rs.map g)).length = (left x rs).length := by
  unfold left
  rw [List.filter_map, List.length_map]
  refine congrArg _ (List.filter_congr fun r hr => ?_)
  show (!decide (f x ∈ g r)) = !decide (x ∈ r)
  refine congrArg _ (decide_eq_decide.mpr ((hg r _).trans ⟨?_, fun h => ⟨x, h, rfl⟩⟩))
  rintro ⟨y, hy, e⟩
  exact hf y (o r hr y hy) x hx e ▸ hy

end

/-! ## With names -/

section
variable {ws rs : List Word} (N : Parts.Named 7 ws rs) (c : ∀ r ∈ rs, r.Nodup ∧ (∀ x ∈ r, x < 7) ∧ 4 ≤ r.length) (h₄ : rs.length = 4)
include N c h₄

theorem none_low {t : Nat} (ht : t < 4) : ¬ ∀ a < 7, a ≠ t → (left a rs).length ≤ 1 := fun one => by
  by_cases two : 2 ≤ (left t rs).length
  · have k {as : List Nat} (h : as.Nodup ∧ (∀ a < 7, a ∈ as ↔ a ≠ t) ∧ ∀ a ∈ as, a < 7) :
        as.Nodup ∧ ∀ a, a ∈ as ↔ a < 7 ∧ a ≠ t :=
      ⟨h.1, fun a => ⟨fun m => ⟨h.2.2 a m, (h.2.1 a (h.2.2 a m)).mp m⟩, fun ⟨l, n⟩ => (h.2.1 a l).mpr n⟩⟩
    match t, ht with
    | 0, _ => obtain ⟨a, b⟩ := k (as := [1, 6, 3, 5, 4, 2]) (by decide); exact dead N c h₄ one two a b tried_0 all_ended
    | 1, _ => obtain ⟨a, b⟩ := k (as := [0, 6, 3, 5, 2, 4]) (by decide); exact dead N c h₄ one two a b tried_1 all_ended
    | 2, _ => obtain ⟨a, b⟩ := k (as := [0, 6, 3, 1, 4, 5]) (by decide); exact dead N c h₄ one two a b tried_2 all_ended
    | 3, _ => obtain ⟨a, b⟩ := k (as := [0, 6, 1, 2, 4, 5]) (by decide); exact dead N c h₄ one two a b tried_3 all_ended
  · have in_all : left 7 rs = rs := List.filter_eq_self.mpr fun r hr => (Bool.not_eq_true' _).mpr <| decide_eq_false fun h => Nat.lt_irrefl 7 ((c r hr).2.1 7 h)
    refine dead (t := 7) (as := [0, 6, 3, 1, 4, 2, 5]) N c h₄ (fun a ha _ => ?_) (by rw [in_all]; omega) (by decide)
      (fun a => ⟨fun m => ?_, fun ⟨l, _⟩ => ?_⟩) tried_7 all_ended
    · by_cases e : a = t
      · rw [e]; omega
      · exact one a ha e
    · have h : ∀ a ∈ [0, 6, 3, 1, 4, 2, 5], a < 7 := by decide
      exact ⟨h a m, Nat.ne_of_lt (h a m)⟩
    · have h : ∀ a < 7, a ∈ [0, 6, 3, 1, 4, 2, 5] := by decide
      exact h a l

theorem none_named {t : Nat} (ht : t < 7) : ¬ ∀ a < 7, a ≠ t → (left a rs).length ≤ 1 := fun one => by
  by_cases l : t < 4
  · exact none_low N c h₄ l one
  have mem {r : Word} {y : Nat} : y ∈ Parts.back 7 r ↔ ∃ x ∈ r, Parts.turn 7 x = y := by
    unfold Parts.back
    rw [List.mem_map]
    exact exists_congr fun x => and_congr List.mem_reverse Iff.rfl
  refine none_low (t := Parts.turn 7 t) N.mirror (fun r hr => ?_) ((List.length_map _).trans h₄)
    (by unfold Parts.turn; rw [ite_eq_left ht]; omega) fun a ha na => ?_
  · obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hr
    obtain ⟨n, o, l⟩ := c r hr'
    refine ⟨nodup_map (Bij.nodup_back.mpr n) fun x _ y _ => Parts.turn_inj 7 x y, fun x hx => ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := mem.mp hx
      exact Parts.turn_lt (o y hy)
    · unfold Parts.back
      rw [List.length_map, List.length_reverse]; exact l
  · have e := Parts.turn_turn ha
    have := left_names (xs := List.range 7) (rs := rs) (f := Parts.turn 7) (g := Parts.back 7) (x := Parts.turn 7 a)
      (fun x _ y _ => Parts.turn_inj 7 x y) (fun r hr y hy => List.mem_range.mpr ((c r hr).2.1 y hy)) (fun r y => mem)
      (List.mem_range.mpr (Parts.turn_lt ha))
    rw [e] at this
    rw [this]
    exact one _ (Parts.turn_lt ha) fun e' => na (by rw [← e', e])

end

/-! ## Any table -/

section
variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs : List α} {rs : List (List α)}

/-- **One field can't be the only one that two of the four lists lack.** -/
theorem not_one (E : Extras ws xs rs) (no : [] ∉ rs) (h₄ : rs.length = 4) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (t : α) :
    ¬ ∀ x ∈ xs, x ≠ t → (left x rs).length ≤ 1 := fun one => by
  have ne {r : List α} (hr : r ∈ rs) : r ≠ [] := fun e => no (e ▸ hr)
  have long : ∀ r ∈ rs, 4 ≤ r.length := fun r hr => by
    by_cases h : ∃ x ∈ xs, x ≠ t ∧ x ∉ r
    · obtain ⟨x, hx', nt, nr⟩ := h
      have m : r ∈ left x rs := mem_left.mpr ⟨hr, nr⟩
      match e : left x rs, one x hx' nt with
      | [s], _ =>
        cases List.mem_singleton.mp (e ▸ m)
        exact REP175.one_list E hx h₇ all (ne hr) e
      | [], _ => rw [e] at m; cases m
    · have le := Cleap.Trace.Obs.length_le_of_nodup (l := xs) (xs := t :: r) hx fun x hx' => by
        by_cases e : x = t
        · exact e ▸ .head _
        · exact .tail _ (by
          by_cases m : x ∈ r
          · exact m
          · exact (h ⟨x, hx', e, m⟩).elim)
      rw [h₇, List.length_cons] at le
      omega
  obtain ⟨ys, P, _, vs, N⟩ := Parts.named_of E.surplus hx E.empty E.distinct fun r hr =>
    ⟨(E.clean r hr).1, (E.clean r hr).2, long r hr, E.absent r hr (ne hr)⟩
  have on (x : α) : x ∈ ys := P.mem_iff.mpr (all x)
  have inj (x y : α) (e : pos x ys = pos y ys) : x = y := Absent.pos_inj (on x) (on y) e
  have lt (x : α) : pos x ys < 7 := h₇ ▸ P.length_eq ▸ Single.pos_lt (on x)
  rw [h₇] at N
  refine none_named N (fun r hr => ?_) ((List.length_map _).trans h₄) (lt t) fun a ha na => ?_
  · obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hr
    refine ⟨nodup_map (E.clean r hr').1 fun x _ y _ => inj x y, fun x hx => ?_, by rw [List.length_map]; exact long r hr'⟩
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
    exact lt y
  · have e := Absent.pos_list (s := 0) (P.nodup_iff.mpr hx)
    have m : a ∈ ys.map fun x => 0 + pos x ys := by
      rw [e, P.length_eq, h₇]; exact List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp m
    rw [Nat.zero_add] at na ⊢
    rw [left_names (xs := xs) (fun x _ y _ => inj x y) (fun r hr => (E.clean r hr).2) (fun r y => List.mem_map) (all x)]
    exact one x (all x) fun e => na (by rw [e])

/-- **At least two fields are each lacking in two or more of four absent lists.** -/
theorem two_crowded (E : Extras ws xs rs) (no : [] ∉ rs) (h₄ : rs.length = 4) (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) :
    2 ≤ (xs.filter fun x => Nat.ble 2 (left x rs).length).length := by
  have low {t : α} (h : ∀ x ∈ xs.filter fun x => Nat.ble 2 (left x rs).length, x = t) : False :=
    not_one E no h₄ hx h₇ all t fun x hx' ne => Decidable.byContradiction fun c =>
      ne (h x (List.mem_filter.mpr ⟨hx', Nat.ble_eq.mpr (by omega)⟩))
  match e : xs.filter fun x => Nat.ble 2 (left x rs).length with
  | _ :: _ :: _ => exact Nat.le_add_left ..
  | [t] => exact (low (t := t) fun x hx => List.mem_singleton.mp (e ▸ hx)).elim
  | [] =>
    match xs, h₇ with
    | t :: _, _ => exact (low (t := t) fun x hx => by rw [e] at hx; cases hx).elim

/-! ## The patterns that are left -/

/-- Do two or more lists lack the field? -/
def crowded (m : List Bool) : Bool := Nat.ble 2 (m.filter (!·)).length

/-- **The patterns of four absent lists that are left.** -/
def patterns : List (List (List Bool)) := REP175A.patterns.filter fun ms => Nat.ble 2 (ms.filter crowded).length

theorem crowded_mask {x : α} : crowded (mask rs x) = Nat.ble 2 (left x rs).length := by
  unfold crowded mask left
  rw [List.filter_map, List.length_map]; rfl

/-- **What is left of step REP175A's three cases.** With four absent lists, two fields at least are each lacking in two of them. -/
theorem remains (hx : xs.Nodup) (h₇ : xs.length = 7) (all : ∀ x, x ∈ xs) (L : REP169.Left ws xs) :
    (∃ rs, rs.length = 4 ∧ Extras ws xs rs ∧ (∀ a ∈ rs, a ∉ ws) ∧ ∃ ys : List α, ys.Perm xs ∧ pattern ys rs ∈ patterns) ∨
    (REP169.Open (Extra.spare ws xs) xs ∧ REP175A.Broken (Extra.spare ws xs) xs) := by
  refine (REP185A.remains hx h₇ all L).imp (fun ⟨rs, h₄, E, a, ys, p, h⟩ => ⟨rs, h₄, E, a, ys, p, List.mem_filter.mpr ⟨h, ?_⟩⟩) id
  have t := two_crowded E (fun h => a _ h E.empty) h₄ hx h₇ all
  rw [← (p.filter _).length_eq] at t
  have e : ys.filter (crowded ∘ mask rs) = ys.filter fun x => Nat.ble 2 (left x rs).length := List.filter_congr fun x _ => crowded_mask
  unfold pattern
  rw [List.filter_map, List.length_map, e]
  exact Nat.ble_eq.mpr t

end

/-- **How many patterns are left**: evaluated, and not a theorem, as in step REP175A. No theorem uses the number. -/
def countLeft : Nat := patterns.length

#guard countLeft = 17064

/-! ## Controls -/

/-- **A pattern that step REP175A leaves and this step excludes**: each field is lacking in one list at most. With two crowded fields a
pattern stays. -/
theorem one_less :
    let full := [true, true, true, true]
    let a := List.replicate 3 full ++ [[true, true, true, false], [true, true, false, true], [true, false, true, true], [false, true, true, true]]
    let b := List.replicate 3 full ++ [[true, true, true, false], [true, true, false, true], [true, false, false, true], [false, true, true, false]]
    let test (ms : List (List Bool)) := fits 3 4 4 4 ms && apart (rows 4 ms) ms && REP175A.twoShort ms
    ((test a, Nat.ble 2 (a.filter crowded).length), (test b, Nat.ble 2 (b.filter crowded).length)) = ((true, false), (true, true)) := by
  decide +kernel

/-- **A search needs its certificate, its known words and its lists.** This one ends, but not without a certificate, without the known
words, or without one of its lists. -/
theorem needs :
    let l := lessons.getD 26 ⟨[], 0, 0, 0, [], 0, [], []⟩
    (ended l, ended { l with cert := [] }, ended { l with known := l.known.map fun _ => [] },
      ended { l with absent := l.absent.dropLast }) = (true, false, false, false) := by decide +kernel

/-- **There are faces that agree and need a lesson**: without lessons the check fails. -/
theorem needs_lessons : triedPart 3 0 [6, 1, 2, 4, 5] [] 0 15 = false := by decide +kernel

end Cleap.Tests.REP186

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.steps_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.steps_cons
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.fewer_last' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.fewer_last
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.place_same' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.place_same
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.ins_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.ins_cons
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.sweep_next' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.sweep_next
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.sweep_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.sweep_bit
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.sweep_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.sweep_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.forced_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.forced_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.get_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.get_all
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.ask₃_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.ask₃_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.entry₃_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.entry₃_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.row₃_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.row₃_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.upto_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.upto_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Several.refuted₃_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Several.refuted₃_eq
/-- info: 'Cleap.Tests.REP186.fine_six' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.fine_six
/-- info: 'Cleap.Tests.REP186.fine_low' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.fine_low
/-- info: 'Cleap.Tests.REP186.fine_high' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.fine_high
/-- info: 'Cleap.Tests.REP186.words_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.words_at
/-- info: 'Cleap.Tests.REP186.same_search' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.same_search
/-- info: 'Cleap.Tests.REP186.close_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.close_eq
/-- info: 'Cleap.Tests.REP186.rest_face' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.rest_face
/-- info: 'Cleap.Tests.REP186.rest_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.rest_left
/-- info: 'Cleap.Tests.REP186.tight_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tight_none
/-- info: 'Cleap.Tests.REP186.known_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.known_of
/-- info: 'Cleap.Tests.REP186.mem_tables' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.mem_tables
/-- info: 'Cleap.Tests.REP186.face_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.face_of
/-- info: 'Cleap.Tests.REP186.mark_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.mark_nil
/-- info: 'Cleap.Tests.REP186.mark_some' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.mark_some
/-- info: 'Cleap.Tests.REP186.lack_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.lack_mem
/-- info: 'Cleap.Tests.REP186.lack_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.lack_of
/-- info: 'Cleap.Tests.REP186.heeded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.heeded
/-- info: 'Cleap.Tests.REP186.agreed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.agreed
/-- info: 'Cleap.Tests.REP186.fork' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.fork
/-- info: 'Cleap.Tests.REP186.still_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.still_sub
/-- info: 'Cleap.Tests.REP186.tried_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_sound
/-- info: 'Cleap.Tests.REP186.proper_word' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.proper_word
/-- info: 'Cleap.Tests.REP186.different_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.different_iff
/-- info: 'Cleap.Tests.REP186.in₇' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.in₇
/-- info: 'Cleap.Tests.REP186.in₆' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.in₆
/-- info: 'Cleap.Tests.REP186.mark_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.mark_bit
/-- info: 'Cleap.Tests.REP186.short_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.short_mem
/-- info: 'Cleap.Tests.REP186.short_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.short_bit
/-- info: 'Cleap.Tests.REP186.full_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.full_bit
/-- info: 'Cleap.Tests.REP186.each_append' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.each_append
/-- info: 'Cleap.Tests.REP186.each_known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.each_known
/-- info: 'Cleap.Tests.REP186.each_same' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.each_same
/-- info: 'Cleap.Tests.REP186.part_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.part_bit
/-- info: 'Cleap.Tests.REP186.below_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.below_bit
/-- info: 'Cleap.Tests.REP186.having_bit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.having_bit
/-- info: 'Cleap.Tests.REP186.each_map' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.each_map
/-- info: 'Cleap.Tests.REP186.sets_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.sets_sound
/-- info: 'Cleap.Tests.REP186.six_at' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.six_at
/-- info: 'Cleap.Tests.REP186.joined_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.joined_eq
/-- info: 'Cleap.Tests.REP186.getD_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.getD_mem
/-- info: 'Cleap.Tests.REP186.fresh_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.fresh_sound
/-- info: 'Cleap.Tests.REP186.others' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.others
/-- info: 'Cleap.Tests.REP186.known_mem' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.known_mem
/-- info: 'Cleap.Tests.REP186.full_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.full_of
/-- info: 'Cleap.Tests.REP186.lesson_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.lesson_sound
/-- info: 'Cleap.Tests.REP186.hit_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.hit_sound
/-- info: 'Cleap.Tests.REP186.served_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.served_sound
/-- info: 'Cleap.Tests.REP186.shown_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.shown_sound
/-- info: 'Cleap.Tests.REP186.dead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.dead
/-- info: 'Cleap.Tests.REP186.tried_0_0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_0_0
/-- info: 'Cleap.Tests.REP186.tried_0_10' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_0_10
/-- info: 'Cleap.Tests.REP186.tried_0_20' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_0_20
/-- info: 'Cleap.Tests.REP186.tried_0_30' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_0_30
/-- info: 'Cleap.Tests.REP186.tried_0_40' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_0_40
/-- info: 'Cleap.Tests.REP186.tried_0_50' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_0_50
/-- info: 'Cleap.Tests.REP186.tried_0_60' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_0_60
/-- info: 'Cleap.Tests.REP186.tried_0_70' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_0_70
/-- info: 'Cleap.Tests.REP186.tried_0_80' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_0_80
/-- info: 'Cleap.Tests.REP186.tried_1_0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_1_0
/-- info: 'Cleap.Tests.REP186.tried_1_22' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_1_22
/-- info: 'Cleap.Tests.REP186.tried_1_44' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_1_44
/-- info: 'Cleap.Tests.REP186.tried_1_66' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_1_66
/-- info: 'Cleap.Tests.REP186.tried_2_0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_2_0
/-- info: 'Cleap.Tests.REP186.tried_2_18' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_2_18
/-- info: 'Cleap.Tests.REP186.tried_2_36' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_2_36
/-- info: 'Cleap.Tests.REP186.tried_2_54' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_2_54
/-- info: 'Cleap.Tests.REP186.tried_2_72' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_2_72
/-- info: 'Cleap.Tests.REP186.tried_3_0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_3_0
/-- info: 'Cleap.Tests.REP186.tried_3_15' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_3_15
/-- info: 'Cleap.Tests.REP186.tried_3_30' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_3_30
/-- info: 'Cleap.Tests.REP186.tried_3_45' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_3_45
/-- info: 'Cleap.Tests.REP186.tried_3_60' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_3_60
/-- info: 'Cleap.Tests.REP186.tried_3_75' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_3_75
/-- info: 'Cleap.Tests.REP186.tried_7_0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_7_0
/-- info: 'Cleap.Tests.REP186.tried_7_15' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_7_15
/-- info: 'Cleap.Tests.REP186.tried_7_30' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_7_30
/-- info: 'Cleap.Tests.REP186.tried_7_45' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_7_45
/-- info: 'Cleap.Tests.REP186.tried_7_60' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_7_60
/-- info: 'Cleap.Tests.REP186.tried_7_75' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_7_75
/-- info: 'Cleap.Tests.REP186.ends_0' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_0
/-- info: 'Cleap.Tests.REP186.ends_8' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_8
/-- info: 'Cleap.Tests.REP186.ends_16' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_16
/-- info: 'Cleap.Tests.REP186.ends_24' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_24
/-- info: 'Cleap.Tests.REP186.ends_32' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_32
/-- info: 'Cleap.Tests.REP186.ends_40' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_40
/-- info: 'Cleap.Tests.REP186.ends_48' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_48
/-- info: 'Cleap.Tests.REP186.ends_51' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_51
/-- info: 'Cleap.Tests.REP186.ends_53' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_53
/-- info: 'Cleap.Tests.REP186.ends_55' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_55
/-- info: 'Cleap.Tests.REP186.ends_57' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_57
/-- info: 'Cleap.Tests.REP186.ends_59' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_59
/-- info: 'Cleap.Tests.REP186.ends_60' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_60
/-- info: 'Cleap.Tests.REP186.ends_61' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_61
/-- info: 'Cleap.Tests.REP186.ends_62' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_62
/-- info: 'Cleap.Tests.REP186.ends_63' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_63
/-- info: 'Cleap.Tests.REP186.ends_64' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_64
/-- info: 'Cleap.Tests.REP186.ends_65' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_65
/-- info: 'Cleap.Tests.REP186.ends_66' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_66
/-- info: 'Cleap.Tests.REP186.ends_67' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_67
/-- info: 'Cleap.Tests.REP186.ends_68' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_68
/-- info: 'Cleap.Tests.REP186.ends_69' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_69
/-- info: 'Cleap.Tests.REP186.ends_70' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_70
/-- info: 'Cleap.Tests.REP186.ends_71' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_71
/-- info: 'Cleap.Tests.REP186.ends_73' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_73
/-- info: 'Cleap.Tests.REP186.ends_75' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_75
/-- info: 'Cleap.Tests.REP186.ends_76' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_76
/-- info: 'Cleap.Tests.REP186.ends_77' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_77
/-- info: 'Cleap.Tests.REP186.ends_78' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_78
/-- info: 'Cleap.Tests.REP186.ends_80' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_80
/-- info: 'Cleap.Tests.REP186.ends_82' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_82
/-- info: 'Cleap.Tests.REP186.ends_83' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_83
/-- info: 'Cleap.Tests.REP186.ends_84' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_84
/-- info: 'Cleap.Tests.REP186.ends_85' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_85
/-- info: 'Cleap.Tests.REP186.ends_86' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_86
/-- info: 'Cleap.Tests.REP186.ends_87' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_87
/-- info: 'Cleap.Tests.REP186.ends_95' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_95
/-- info: 'Cleap.Tests.REP186.ends_100' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_100
/-- info: 'Cleap.Tests.REP186.ends_103' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_103
/-- info: 'Cleap.Tests.REP186.ends_104' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_104
/-- info: 'Cleap.Tests.REP186.ends_105' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_105
/-- info: 'Cleap.Tests.REP186.ends_106' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_106
/-- info: 'Cleap.Tests.REP186.ends_107' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_107
/-- info: 'Cleap.Tests.REP186.ends_108' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_108
/-- info: 'Cleap.Tests.REP186.ends_109' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_109
/-- info: 'Cleap.Tests.REP186.ends_110' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_110
/-- info: 'Cleap.Tests.REP186.ends_115' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_115
/-- info: 'Cleap.Tests.REP186.ends_123' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_123
/-- info: 'Cleap.Tests.REP186.ends_128' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_128
/-- info: 'Cleap.Tests.REP186.ends_132' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_132
/-- info: 'Cleap.Tests.REP186.ends_135' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_135
/-- info: 'Cleap.Tests.REP186.ends_138' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_138
/-- info: 'Cleap.Tests.REP186.ends_140' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_140
/-- info: 'Cleap.Tests.REP186.ends_142' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_142
/-- info: 'Cleap.Tests.REP186.ends_144' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_144
/-- info: 'Cleap.Tests.REP186.ends_146' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_146
/-- info: 'Cleap.Tests.REP186.ends_148' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_148
/-- info: 'Cleap.Tests.REP186.ends_149' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_149
/-- info: 'Cleap.Tests.REP186.ends_150' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_150
/-- info: 'Cleap.Tests.REP186.ends_151' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_151
/-- info: 'Cleap.Tests.REP186.ends_152' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_152
/-- info: 'Cleap.Tests.REP186.ends_153' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.ends_153
/-- info: 'Cleap.Tests.REP186.every_take' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.every_take
/-- info: 'Cleap.Tests.REP186.every_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.every_all
/-- info: 'Cleap.Tests.REP186.faces_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.faces_length
/-- info: 'Cleap.Tests.REP186.joined_tried' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.joined_tried
/-- info: 'Cleap.Tests.REP186.tried_0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_0
/-- info: 'Cleap.Tests.REP186.tried_1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_1
/-- info: 'Cleap.Tests.REP186.tried_2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_2
/-- info: 'Cleap.Tests.REP186.tried_3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_3
/-- info: 'Cleap.Tests.REP186.tried_7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.tried_7
/-- info: 'Cleap.Tests.REP186.all_ended' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.all_ended
/-- info: 'Cleap.Tests.REP186.left_names' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.left_names
/-- info: 'Cleap.Tests.REP186.none_low' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.none_low
/-- info: 'Cleap.Tests.REP186.none_named' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.none_named
/-- info: 'Cleap.Tests.REP186.not_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.not_one
/-- info: 'Cleap.Tests.REP186.two_crowded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.two_crowded
/-- info: 'Cleap.Tests.REP186.crowded_mask' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.crowded_mask
/-- info: 'Cleap.Tests.REP186.remains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.remains
/-- info: 'Cleap.Tests.REP186.one_less' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.one_less
/-- info: 'Cleap.Tests.REP186.needs' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.needs
/-- info: 'Cleap.Tests.REP186.needs_lessons' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP186.needs_lessons
