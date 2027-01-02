import Cleap.Tests.REP186Sound

/-!
# Cleap.Tests.REP203Ways: how the two tight faces fit together (step REP203)

doc/trace/REP203.md; results in doc/reports/REPORT-REP203.md. Two fields `a` and `b` of a table for seven fields are
in all its absent lists, so the
faces without `a` and without `b` are tight, and each is one of six known tables. A *side* is such a table with the place of the other field
in it, as one number below 36.

* **`is_way`**: the two sides are one of `ways`, those that are the same without both fields.
* **`all_ways`**: there are 172, and each is a turn of one of the 54 of `firsts`: the two fields change places, all
  tails are read backwards,
  or both. `backwards`: what a table turns into.
* Controls. `each_needed`: without any one of the 54, some way is left. `other_table`: with one word more or less, a face fits no other one.
-/

namespace Cleap.Tests.REP203

open Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest Reuse Open Open.Several Bij Seven
open Absent (Word)
open REP152 (none₆ key named fit flip tight_of Is)

set_option Elab.async false
set_option maxRecDepth 100000

/-- The table of a side. -/
def tableOf (n : Nat) : Nat := none₆.getD (n / 6) 0

/-- What is left of each side without the other field. -/
noncomputable def keys : List (Nat × Nat) := (List.range 36).map fun n => (n, key (tableOf n) (n % 6))

/-- **The ways to put two tight faces together.** -/
noncomputable def ways : List (Nat × Nat) :=
  keys.flatMap fun x => (keys.filter fun y => Nat.beq x.2 y.2).map fun y => (x.1, y.1)

/-- **Two tight faces of one table are one of the ways.** -/
theorem is_way {ws rs : List Word} (N : Parts.Named 7 ws rs) (c : ∀ r ∈ rs, ∀ x ∈ r, x < 7) {a b : Nat} (ha : a < 7) (hb : b < 7)
    (ne : a ≠ b) (la : ∀ r ∈ rs, a ∈ r) (lb : ∀ r ∈ rs, b ∈ r) :
    ∃ w ∈ ways, (Is ws a (tableOf w.1) ∧ named a b = w.1 % 6) ∧ Is ws b (tableOf w.2) ∧ named b a = w.2 % 6 := by
  have side {a : Nat} (ha : a < 7) (la : ∀ r ∈ rs, a ∈ r) : ∃ k < 6, Is ws a (none₆.getD k 0) := by
    have e : left a rs = [] := by
      match e : left a rs with
      | [] => rfl
      | r :: _ =>
        obtain ⟨h, n⟩ := mem_left.mp (e ▸ .head _ : r ∈ left a rs)
        exact (n (la r h)).elim
    have P := N.part (n := 6) (fun g hg x hx => Nat.le_of_lt_succ (c g hg x hx)) (Nat.le_of_lt_succ ha)
    rw [REP186.rest_face fun v hv x hx => N.lt hv x hx, REP186.rest_left, e] at P
    have R : Runs (face a ws) (List.range 6) := List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
      rw [List.getElem_range, List.getElem_range]
      exact P.words _ (Parts.mem_sure.mpr (.inr (.inl ⟨i, j, hij, by rwa [List.length_range] at hj, rfl⟩)))
    obtain ⟨n, hn, i⟩ := tight_of (REP186.tight_none P.table (Reuse.nodup_range _) (by decide)) R P.table
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hn
    exact ⟨k, hk, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; exact i⟩
  obtain ⟨k, hk, ia⟩ := side ha la
  obtain ⟨l, hl, ib⟩ := side hb lb
  have lt {a b : Nat} (ha : a < 7) (hb : b < 7) (ne : a ≠ b) : named a b < 6 := by
    unfold REP152.named
    by_cases h : b < a
    · rw [ite_eq_left h]; omega
    · rw [ite_eq_right h]; omega
  have same : key (none₆.getD k 0) (named a b) = key (none₆.getD l 0) (named b a) := by
    rcases Nat.lt_or_gt_of_ne ne with h | h
    · rw [show named b a = a from ite_eq_left h, show named a b = b - 1 from ite_eq_right (by omega), fit hb h ib ia]
    · rw [show named a b = b from ite_eq_left h, show named b a = a - 1 from ite_eq_right (by omega), fit ha h ia ib]
  have hx := lt ha hb ne
  have hy := lt hb ha ne.symm
  have div {k i : Nat} (hi : i < 6) : (6 * k + i) / 6 = k ∧ (6 * k + i) % 6 = i := ⟨by omega, by omega⟩
  have at_ {k i : Nat} (hk : k < 6) (hi : i < 6) : (6 * k + i, key (none₆.getD k 0) i) ∈ keys :=
    List.mem_map.mpr ⟨6 * k + i, List.mem_range.mpr (by omega), by rw [tableOf, (div hi).1, (div hi).2]⟩
  refine ⟨(6 * k + named a b, 6 * l + named b a), List.mem_flatMap.mpr ⟨_, at_ hk hx, List.mem_map.mpr ⟨_, List.mem_filter.mpr
    ⟨at_ hl hy, ?_⟩, rfl⟩⟩, ⟨?_, (div hx).2.symm⟩, ?_, (div hy).2.symm⟩
  · rw [same]; exact Nat.beq_refl _
  · show Is ws a (none₆.getD ((6 * k + named a b) / 6) 0); rw [(div hx).1]; exact ia
  · show Is ws b (none₆.getD ((6 * l + named b a) / 6) 0); rw [(div hy).1]; exact ib

/-! ## Turns -/

/-- Which of the six tables each one is when its tails are read backwards, with the places from the other end. -/
def backs : List Nat := [0, 2, 1, 5, 4, 3]

theorem backwards : ((List.range 6).all fun k => Nat.beq (flip (none₆.getD k 0)) (none₆.getD (backs.getD k 0) 0)) = true := by
  decide +kernel

/-- A side backwards. -/
def back (n : Nat) : Nat := 6 * backs.getD (n / 6) 0 + (5 - n % 6)

/-- What a way turns into. -/
def turned (w : Nat × Nat) : List (Nat × Nat) := [w, (w.2, w.1), (back w.1, back w.2), (back w.2, back w.1)]

/-- **One way of each class.** -/
def firsts : List (Nat × Nat) := [
  (0, 0), (0, 24), (0, 25), (0, 30), (0, 31), (1, 1), (1, 14), (1, 15), (2, 2), (2, 3), (2, 20), (2, 21), (2, 26), (2, 27), (2, 32),
  (2, 33), (6, 6), (6, 7), (7, 7), (8, 8), (8, 9), (9, 9), (10, 10), (10, 11), (10, 34), (10, 35), (11, 11), (11, 34), (11, 35),
  (18, 18), (18, 19), (19, 19), (20, 20), (20, 21), (20, 26), (20, 27), (20, 32), (20, 33), (21, 21), (21, 26), (21, 27), (21, 32),
  (22, 22), (22, 23), (22, 28), (22, 29), (23, 23), (23, 28), (23, 29), (24, 24), (24, 25), (25, 25), (26, 26), (26, 27)]

/-- Whether each way is a turn of one of these. -/
noncomputable def reached (fs : List (Nat × Nat)) : Bool := ways.all fun w => fs.any fun f => (turned f).contains w

/-- **The 172 ways are 54, up to exchange and reading backwards**, and all turns of a way are ways. -/
theorem all_ways : ways.length = 172 ∧ firsts.length = 54 ∧ reached firsts = true ∧
    (firsts.all fun f => (turned f).all ways.contains) = true := by decide +kernel

/-- **None of the 54 can be left out.** -/
theorem each_needed : (firsts.all fun f => !reached (firsts.erase f)) = true := by decide +kernel

/-- **With a word more or less, a face fits no other one**: here the first side, and a tail without the other field. -/
theorem other_table : ([[1], [2, 1], [3, 4, 1]].all fun w =>
    (fun n => keys.all fun y => !Nat.beq n y.2) (key ((tableOf 0).xor (Nat.pow 2 (REP150.S₆.code w))) 0)) = true := by decide +kernel

end Cleap.Tests.REP203

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP203.is_way' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP203.is_way
/-- info: 'Cleap.Tests.REP203.backwards' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP203.backwards
/-- info: 'Cleap.Tests.REP203.all_ways' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP203.all_ways
/-- info: 'Cleap.Tests.REP203.each_needed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP203.each_needed
/-- info: 'Cleap.Tests.REP203.other_table' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP203.other_table
