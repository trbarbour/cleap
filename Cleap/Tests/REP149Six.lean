import Cleap.Bridge.REP149Seven
import Cleap.Tests.REP111Empty
import Cleap.Tests.REP141Sizes
import Cleap.Tests.REP149TwoStarts
import Cleap.Tests.REP149FourStarts

/-!
# Cleap.Tests.REP149Six: the empty list and one absent list on six fields, and two absent lists on seven (step REP149)

doc/TASK-LEAN-AFTER-1314.md; results in doc/reports/REPORT-REP149.md.

* `Two.none`, `Four.none`: what the certificates say about the lists `0 1` and `0 1 2 3`.
* **`six`**: let the extra lists of a table for six fields be the empty one and an absent one. Then the absent one has five fields
  or six.
* **`seven`**: let the extra lists of a table for seven fields be the empty one and two absent ones. Then these have the same three
  fields, or five fields each with three in common.
* **`seven_same`**: they have the same three fields, if no table for six fields lacks a list of five fields in this way. This is
  the only premise that is left.
* Controls. `five`: with five fields there is such a table. `wrong_step`, `lost_step`: a certificate with one step changed, or
  without the last one, is refused.
-/

namespace Cleap.Tests.REP149

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Bij Reuse
open Absent (Word)
open Rest (With₀ common common_room mem_common)

/-! ## Six fields -/

theorem Two.none {F : Word → Prop} : ¬ Exact [0, 1] (List.range 6) F :=
  none_of (by decide) (by decide) Two.triples_bad.1 Two.parts_done Two.starts_done Two.tops_done Two.closed

theorem Four.none {F : Word → Prop} : ¬ Exact [0, 1, 2, 3] (List.range 6) F :=
  none_of (by decide) (by decide) Four.triples_bad.1 Four.parts_done Four.starts_done Four.tops_done Four.closed

variable {α : Type} [DecidableEq α] {ws : List (List α)} {xs p q : List α}

/-- The letters of `p` can have the names `0`, `1`, and so on. -/
theorem numbered {F : List α → Prop} (h : Exact p xs F) (hx : xs.Nodup) (h₆ : xs.length = 6) (hp : p.Nodup)
    (op : ∀ x ∈ p, x ∈ xs) : ∃ G, Exact (List.range p.length) (List.range 6) G := by
  match p, h, hp, op with
  | [], h, _, _ => exact (h.not_empty fun e => by rw [e] at h₆; cases h₆).elim
  | a :: p, h, hp, op =>
    let ys := (a :: p) ++ xs.filter fun x => !decide (x ∈ a :: p)
    have hy : ys.Nodup := List.nodup_append.mpr ⟨hp, hx.sublist List.filter_sublist, fun x hx y hy e => by
      have := (List.mem_filter.mp hy).2
      rw [← e, decide_eq_true hx] at this; cases this⟩
    have oy : ∀ y ∈ ys, y ∈ xs := fun y hy => (List.mem_append.mp hy).elim (op y) fun h => (List.mem_filter.mp h).1
    have yo : ∀ x ∈ xs, x ∈ ys := fun x hx => by
      by_cases hp : x ∈ a :: p
      · exact List.mem_append_left _ hp
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx, by rw [decide_eq_false hp]; rfl⟩)
    have hl : ys.length = 6 := h₆ ▸ Nat.le_antisymm (length_le_of_nodup hy oy) (length_le_of_nodup hx yo)
    have at_ {i : Nat} (hi : i ∈ List.range 6) : ∃ h : i < ys.length, ys.getD i a = ys[i] :=
      have h : i < ys.length := hl ▸ List.mem_range.mp hi
      ⟨h, (List.getElem_eq_getD (h := h) a).symm⟩
    have e : (List.range (a :: p).length).map (fun i => ys.getD i a) = a :: p := by
      refine List.ext_getElem (by rw [List.length_map, List.length_range]) fun i h₁ h₂ => ?_
      rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_append_left h₂,
        List.getElem?_eq_getElem h₂]
      rfl
    have short : (a :: p).length ≤ 6 := h₆ ▸ length_le_of_nodup hp op
    refine ⟨_, Exact.onto (σ := fun i => ys.getD i a) (ys := List.range 6) (e.symm ▸ h) (fun i hi j hj e => ?_) (fun x hx => ?_)
      (fun i hi => ?_) fun i hi => List.mem_range.mpr (Nat.lt_of_lt_of_le (List.mem_range.mp hi) short)⟩
    · obtain ⟨hi, e₁⟩ := at_ hi
      obtain ⟨hj, e₂⟩ := at_ hj
      exact hy.getElem_inj.mp (e₁.symm.trans (e.trans e₂))
    · obtain ⟨i, hi, e⟩ := List.getElem_of_mem (yo x hx)
      have hi' : i ∈ List.range 6 := List.mem_range.mpr (hl ▸ hi)
      exact ⟨i, hi', (at_ hi').2.trans e⟩
    · obtain ⟨hi, e⟩ := at_ hi
      exact e ▸ oy _ (List.getElem_mem hi)

/-- **Six fields: the absent list has five fields or six.** -/
theorem six {F : List α → Prop} (h : Exact p xs F) (hx : xs.Nodup) (h₆ : xs.length = 6) (hp : p.Nodup)
    (op : ∀ x ∈ p, x ∈ xs) : 5 ≤ p.length := by
  obtain ⟨G, hG⟩ := numbered h hx h₆ hp op
  refine Nat.le_of_not_lt fun l => ?_
  match p.length, l, hG with
  | 0, _, hG => exact hG.not_empty (by decide)
  | 1, _, hG => exact hG.lone.not_one (x := 0) (by decide) rfl
  | 2, _, hG => exact Two.none hG
  | 3, _, hG => exact hG.lone.not_three (a := 0) (b := 1) (c := 2) (by decide) (by decide) rfl
  | 4, _, hG => exact Four.none hG

/-- **The same, for the list of tails.** -/
theorem six_tails (S : Rest.Surplus ws xs [p, []]) (hx : xs.Nodup) (h₆ : xs.length = 6) (hd : ws.Nodup) (hp : p.Nodup)
    (op : ∀ x ∈ p, x ∈ xs) (a : p ∉ ws) : 5 ≤ p.length :=
  six (exact_of S hx (fun e => by rw [e] at h₆; cases h₆) hd ⟨hp, op⟩ a) hx h₆ hp op

/-! ## Seven fields -/

/-- A field that is in `q` alone: `p` has five fields or six. -/
theorem long_of (h : With₀ ws xs p q) (hx : xs.Nodup) (h₇ : xs.length = 7) {x : α} (hp : x ∉ p) (hq : x ∈ q) : 5 ≤ p.length := by
  have l := without_length hx ((h.clean q (.tail _ (.head _))).2 x hq)
  have h₀ : without x xs ≠ [] := fun e => by rw [e, List.length_nil] at l; omega
  have c := h.clean p (.head _)
  exact six (h.exact hx hp hq h₀) (hx.sublist List.filter_sublist) (by omega) c.1 fun y hy =>
    mem_without.mpr ⟨c.2 y hy, fun e => hp (e ▸ hy)⟩

theorem common_length {p q : List α} (h : ∀ x ∈ p, x ∈ q) : common p q = p :=
  List.filter_eq_self.mpr fun x hx => decide_eq_true (h x hx)

/-- Two lists with the same letters have three each. -/
theorem three_of (h : With₀ ws xs p q) (hx : xs.Nodup) (h₇ : xs.length = 7) (same : ∀ x, x ∈ p ↔ x ∈ q) :
    p.length = 3 ∧ q.length = 3 := by
  have c := REP141.common_three h hx (Nat.le_of_eq h₇.symm)
  rw [common_length fun x hx => (same x).mp hx] at c
  have t := h.two hx fun e => by rw [e] at h₇; cases h₇
  have n : p.length ≠ 2 := fun e => h.not_two e same
  have cp := h.clean p (.head _)
  have cq := h.clean q (.tail _ (.head _))
  have l₁ := length_le_of_nodup cp.1 fun x hx => (same x).mp hx
  have l₂ := length_le_of_nodup cq.1 fun x hx => (same x).mpr hx
  have e : p.length = 3 := Nat.le_antisymm c (Nat.lt_of_le_of_ne t n.symm)
  exact ⟨e, Nat.le_antisymm (e ▸ l₂) (e ▸ l₁)⟩

/-- **Seven fields, the empty list and two absent ones**: the two have the same three fields, or five fields each with three in
common. -/
theorem seven (h : With₀ ws xs p q) (hx : xs.Nodup) (h₇ : xs.length = 7) :
    (p.length = 3 ∧ q.length = 3 ∧ ∀ x, x ∈ p ↔ x ∈ q) ∨ (p.length = 5 ∧ q.length = 5 ∧ (common p q).length = 3) := by
  have cp := h.clean p (.head _)
  have cq := h.clean q (.tail _ (.head _))
  have c := REP141.common_three h hx (Nat.le_of_eq h₇.symm)
  have r := common_room cp.1 cq.1 cp.2 cq.2
  have long {p q : List α} (h : With₀ ws xs p q) (c : (common p q).length ≤ 3) (l : 5 ≤ p.length) : 5 ≤ q.length := by
    obtain ⟨x, hp, hq⟩ : ∃ x ∈ p, x ∉ q := Decidable.byContradiction fun no => by
      rw [common_length fun x hx => Decidable.byContradiction fun n => no ⟨x, hx, n⟩] at c
      omega
    exact long_of h.swap hx h₇ hq hp
  by_cases same : ∀ x ∈ xs, x ∈ p ↔ x ∈ q
  · have same : ∀ x, x ∈ p ↔ x ∈ q := fun x => ⟨fun h => (same x (cp.2 x h)).mp h, fun h => (same x (cq.2 x h)).mpr h⟩
    obtain ⟨a, b⟩ := three_of h hx h₇ same
    exact .inl ⟨a, b, same⟩
  · refine .inr ?_
    have c' := REP141.common_three h.swap hx (Nat.le_of_eq h₇.symm)
    have : 5 ≤ p.length ∧ 5 ≤ q.length := by
      by_cases h₁ : ∀ x ∈ p, x ∈ q
      · obtain ⟨x, hq, hp⟩ : ∃ x ∈ q, x ∉ p := Decidable.byContradiction fun no => same fun x _ =>
          ⟨h₁ x, fun hq => Decidable.byContradiction fun n => no ⟨x, hq, n⟩⟩
        have l := long_of h hx h₇ hp hq
        exact ⟨l, long h c l⟩
      · obtain ⟨x, hp, hq⟩ : ∃ x ∈ p, x ∉ q := Decidable.byContradiction fun no => h₁ fun x hp =>
          Decidable.byContradiction fun n => no ⟨x, hp, n⟩
        have l := long_of h.swap hx h₇ hq hp
        exact ⟨long h.swap c' l, l⟩
    exact ⟨by omega, by omega, by omega⟩

/-- **With the premise that is left the two lists have the same three fields.** The premise is about six fields and an absent
list of five. A SAT solver confirms it; there is no certificate in Lean. -/
theorem seven_same (no : ∀ F, ¬ Exact [0, 1, 2, 3, 4] (List.range 6) F) (h : With₀ ws xs p q) (hx : xs.Nodup)
    (h₇ : xs.length = 7) : p.length = 3 ∧ q.length = 3 ∧ ∀ x, x ∈ p ↔ x ∈ q := by
  refine (seven h hx h₇).resolve_right fun ⟨h₅, h₅', h₃⟩ => ?_
  obtain ⟨x, hq, hp⟩ : ∃ x ∈ q, x ∉ p := Decidable.byContradiction fun n => by
    have cp := h.clean p (.head _)
    have cq := h.clean q (.tail _ (.head _))
    have sub : ∀ x ∈ q, x ∈ common p q := fun x hx => mem_common.mpr
      ⟨Decidable.byContradiction fun np => n ⟨x, hx, np⟩, hx⟩
    have := length_le_of_nodup cq.1 sub
    omega
  have l := without_length hx ((h.clean q (.tail _ (.head _))).2 x hq)
  have h₀ : without x xs ≠ [] := fun e => by rw [e, List.length_nil] at l; omega
  have c := h.clean p (.head _)
  obtain ⟨G, hG⟩ := numbered (h.exact hx hp hq h₀) (hx.sublist List.filter_sublist) (by omega) c.1 fun y hy =>
    mem_without.mpr ⟨c.2 y hy, fun e => hp (e ▸ hy)⟩
  rw [h₅] at hG
  exact no G hG

/-! ## Controls -/

-- This instance uses the axiom of choice.
attribute [-instance] Fin.instLinearOrderPackage

/-- **With five fields there is such a table** (step REP100), so the argument can't hold for any number of fields. -/
theorem five : Exact [0, 1, 2, 3, 4] (digits 5) (· ∈ REP100Cases.emptyTable.erase []) :=
  exact_of REP111Empty.five.1 (List.nodup_finRange 5) (by decide) REP111Empty.five.2.1 ⟨by decide, fun x _ => List.mem_finRange x⟩
    REP111Empty.five.2.2

set_option maxRecDepth 100000 in
/-- **A certificate with one step changed is refused.** -/
theorem wrong_step : Two.check (Two.after (Two.ends ++ sets Two.tops)) [0] (Two.last.set 0 84) = false := by decide +kernel

set_option maxRecDepth 100000 in
/-- **And one without its last step.** -/
theorem lost_step : Two.check (Two.after (Two.ends ++ sets Two.tops)) [0] Two.last.dropLast = false := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Alone.in_words' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Alone.in_words
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Alone.clash_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Alone.clash_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Alone.left_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Alone.left_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Alone.Holds.add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Alone.Holds.add
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Alone.branch_new' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Alone.branch_new
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Alone.narrow_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Alone.narrow_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Alone.keeps_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Alone.keeps_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Alone.twice_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Alone.twice_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Alone.two_words' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Alone.two_words
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Alone.step_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Alone.step_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Alone.walk_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Alone.walk_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Alone.load_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Alone.load_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Alone.starts_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Alone.starts_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Alone.refuted_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Alone.refuted_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Alone.dead_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Alone.dead_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Bij.exact_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Bij.exact_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Bij.Exact.onto' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Bij.Exact.onto
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Bij.Exact.back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Bij.Exact.back
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Bij.Exact.not_empty' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Bij.Exact.not_empty
/-- info: 'Cleap.Trace.Obs.FieldsEnv.single_of' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.single_of
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.With₀.exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.With₀.exact
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.With₀.same_letters' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.With₀.same_letters
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Rest.With₀.not_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Rest.With₀.not_two
/-- info: 'Cleap.Tests.REP149.void_of_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.void_of_check
/-- info: 'Cleap.Tests.REP149.void_of_checks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.void_of_checks
/-- info: 'Cleap.Tests.REP149.word_code' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.word_code
/-- info: 'Cleap.Tests.REP149.word_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.word_mem
/-- info: 'Cleap.Tests.REP149.void_of_bad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.void_of_bad
/-- info: 'Cleap.Tests.REP149.after_known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.after_known
/-- info: 'Cleap.Tests.REP149.at_' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.at_
/-- info: 'Cleap.Tests.REP149.names_inj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.names_inj
/-- info: 'Cleap.Tests.REP149.names_onto' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.names_onto
/-- info: 'Cleap.Tests.REP149.image_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.image_exact
/-- info: 'Cleap.Tests.REP149.image_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.image_mem
/-- info: 'Cleap.Tests.REP149.images_void' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.images_void
/-- info: 'Cleap.Tests.REP149.none_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.none_of
/-- info: 'Cleap.Tests.REP149.Two.triples_bad' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.Two.triples_bad
/-- info: 'Cleap.Tests.REP149.Four.triples_bad' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.Four.triples_bad
/-- info: 'Cleap.Tests.REP149.Two.parts_done' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.Two.parts_done
/-- info: 'Cleap.Tests.REP149.Two.starts_done' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.Two.starts_done
/-- info: 'Cleap.Tests.REP149.Two.tops_done' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.Two.tops_done
/-- info: 'Cleap.Tests.REP149.Two.closed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.Two.closed
/-- info: 'Cleap.Tests.REP149.Four.parts_done' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.Four.parts_done
/-- info: 'Cleap.Tests.REP149.Four.starts_done' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.Four.starts_done
/-- info: 'Cleap.Tests.REP149.Four.tops_done' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.Four.tops_done
/-- info: 'Cleap.Tests.REP149.Four.closed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.Four.closed
/-- info: 'Cleap.Tests.REP149.Two.none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.Two.none
/-- info: 'Cleap.Tests.REP149.Four.none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.Four.none
/-- info: 'Cleap.Tests.REP149.numbered' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.numbered
/-- info: 'Cleap.Tests.REP149.six' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.six
/-- info: 'Cleap.Tests.REP149.six_tails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.six_tails
/-- info: 'Cleap.Tests.REP149.long_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.long_of
/-- info: 'Cleap.Tests.REP149.common_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.common_length
/-- info: 'Cleap.Tests.REP149.three_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.three_of
/-- info: 'Cleap.Tests.REP149.seven' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.seven
/-- info: 'Cleap.Tests.REP149.seven_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.seven_same
/-- info: 'Cleap.Tests.REP149.five' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.five
/-- info: 'Cleap.Tests.REP149.wrong_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.wrong_step
/-- info: 'Cleap.Tests.REP149.lost_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP149.lost_step

end Cleap.Tests.REP149
