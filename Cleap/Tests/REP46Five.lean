import Cleap.Bridge.REP46Bound
import Cleap.Tests.REP29Three

/-!
# Cleap.Tests.REP46Five: 226 orders for five shared fields (step REP46)

doc/TASK-LEAN-AFTER-726.md; results in doc/reports/REPORT-REP46.md. doc/REVIEW-LEAN-AFTER-726.md has a list of tails for
each number of fields that are left. Here it is data that nothing relies on until it is checked.

* **`candidate_passes`** (the certificate): the list passes the condition, computed by the kernel.
* **`candidate_iff`** (the theorem about clients): so its orders decide every client, for up to five bits in any nesting.
* **`counts`, `candidate_least`** (the restricted claim): these are 18, 57 and 226 orders for three, four and five
  fields, and no family that meets the condition has fewer. A smaller family that decides without meeting the condition
  isn't excluded.
* Controls: a tail left out, one written twice, the field that is left alone, and a tail with every field. The last two
  have programs that a client tells apart and the remaining tests don't (`single_needed`, `full_needed`).
* `swap_same`, `swap_differs`: the 226 orders, computed, for two pairs of programs with five fields.
-/

namespace Cleap.Tests.REP46Five

open Cleap.Trace Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv
open Cleap.Tests.TraceCount (Bit)
open Cleap.Tests.REP27Env (toss Fields)

attribute [-instance] Fin.instLinearOrderPackage

/-! ## The candidate -/

section Candidate

private abbrev a {k : Nat} : Fin (k + 1) := ⟨0, Nat.succ_pos _⟩
private abbrev b {k : Nat} : Fin (k + 2) := ⟨1, Nat.succ_lt_succ (Nat.succ_pos _)⟩
private abbrev c {k : Nat} : Fin (k + 3) := ⟨2, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _))⟩
private abbrev d {k : Nat} : Fin (k + 4) := ⟨3, Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _)))⟩
private abbrev e : Fin 5 := ⟨4, Nat.lt_succ_self 4⟩

/-- The tails of the review, printed by `scripts/rep46/tails.py`. For six fields or more there are none. -/
def candidate : Patterns
  | 0 => [[]]
  | 1 => [[], [a]]
  | 2 => [[], [a, b]]
  | 3 => [[], [c, b, a], [a, b], [a, c], [b, c]]
  | 4 => [[], [b, a], [b, d], [c, a], [c, b], [c, d], [d, a], [a, b, c], [a, d, b], [a, d, c], [d, b, c], [b, a, c,
    d], [b, d, c, a], [c, a, b, d], [c, d, b, a], [d, a, c, b]]
  | 5 => [[], [a, b], [a, b, c, d, e], [a, b, e, d, c], [a, c], [a, c, b, d], [a, c, b, e], [a, d], [a, d, b, c], [a,
    d, b, e], [a, d, c, e], [a, d, e, c, b], [a, e], [a, e, b, c], [a, e, b, d], [a, e, c, d], [b, a, c, e, d], [b,
    c], [b, c, a, d], [b, c, a, e], [b, d], [b, d, a, c], [b, d, a, e], [b, d, c, e], [b, d, e, c, a], [b, e], [b, e,
    a, c], [b, e, a, d], [b, e, c, d], [c, a, e, d, b], [c, b, a], [c, b, a, d, e], [c, b, e, d, a], [c, d], [c, d, a,
    b], [c, d, a, e], [c, d, b, e], [c, d, e, b, a], [c, e], [c, e, a, b], [c, e, a, d], [c, e, b, d], [d, a, c, e,
    b], [d, b, a], [d, b, a, e, c], [d, b, c, e, a], [d, c, a], [d, c, a, b, e], [d, c, b], [d, e], [d, e, a, b], [d,
    e, a, c], [d, e, b, c], [e, a, c, d, b], [e, b, a], [e, b, a, d, c], [e, b, c, d, a], [e, c, a], [e, c, a, b, d],
    [e, c, b], [e, d, a], [e, d, a, b, c], [e, d, b], [e, d, c], [e, d, c, b, a]]
  | _ => []

/-- **The certificate**, for each number of fields that are left. -/
theorem candidate_passes : ∀ k ≤ 5, passes (candidate k) (targets k) (digits k) = true := by
  have h : ∀ k : Fin 6, passes (candidate k) (targets k) (digits k) = true := by decide +kernel
  exact fun k hk => h ⟨k, Nat.lt_succ_of_le hk⟩

/-- The shorter check says so too, and covers the tails with every field. -/
theorem candidate_covers : ∀ k ≤ 5, Passes (candidate k) (seqs (digits k) k) (digits k) := by
  have h : ∀ k : Fin 6, covers (candidate k) (digits k) = true := by decide +kernel
  refine fun k hk => covers_passes (h ⟨k, Nat.lt_succ_of_le hk⟩) fun t ht => ?_
  have hk' : (digits k).length = k := List.length_finRange
  rwa [hk']

end Candidate

/-! ## The theorem about clients -/

section Clients

variable {c : Ty} {d : Tm [] c} {e e' : Tm [.shared c] .bit}

theorem candidate_meets (h : (Leaf.all c).length ≤ 5) : Meets (family candidate c) :=
  family_meets fun k hk => candidate_passes k (Nat.le_trans hk h)

/-- **These orders decide every client** that shares the result of a piece, for up to five bits in any nesting. -/
theorem candidate_iff (h : (Leaf.all c).length ≤ 5) : (∀ o ∈ family candidate c, SameOn d e e' (order o.1 o.2)) ↔
    ∀ {b : Ty} (t : Tm [.shared .bit, .shared c] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) :=
  enough (candidate_meets h)

/-- The same, computed for given programs. -/
def decides (d : Tm [] c) (e e' : Tm [.shared c] .bit) : Bool :=
  (family candidate c).all fun o => sameWhole d e e' o.1 o.2

theorem decides_iff (h : (Leaf.all c).length ≤ 5) : decides d e e' = true ↔
    ∀ {b : Ty} (t : Tm [.shared .bit, .shared c] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) :=
  (List.all_eq_true.trans (forall_congr' fun _ => imp_congr Iff.rfl sameWhole_iff)).trans (candidate_iff h)

end Clients

/-! ## The numbers -/

theorem numbers : (List.range 6).map (total fun k => (candidate k).length) = [1, 3, 7, 18, 57, 226] ∧
    (List.range 6).map (total low) = [1, 3, 7, 18, 57, 226] := by decide +kernel

/-- **18, 57 and 226 orders**, in every nesting. Step REP29 has 26, 108 and 552. -/
theorem counts {c : Ty} : ((Leaf.all c).length = 3 → (family candidate c).length = 18) ∧
    ((Leaf.all c).length = 4 → (family candidate c).length = 57) ∧
    ((Leaf.all c).length = 5 → (family candidate c).length = 226) := by
  have h : total (fun k => (candidate k).length) 3 = 18 ∧ total (fun k => (candidate k).length) 4 = 57 ∧
      total (fun k => (candidate k).length) 5 = 226 := by decide +kernel
  rw [family_length]
  exact ⟨fun e => by rw [e]; exact h.1, fun e => by rw [e]; exact h.2.1, fun e => by rw [e]; exact h.2.2⟩

/-- **No family that meets the condition is smaller.** -/
theorem candidate_least {c : Ty} (h : (Leaf.all c).length ≤ 5) {F : List (List (Leaf c) × List (Leaf c))}
    (hF : Meets F) : (family candidate c).length ≤ F.length := by
  have same : ∀ n : Fin 6, total (fun k => (candidate k).length) n = total low n := by decide +kernel
  rw [family_length, same ⟨_, Nat.lt_succ_of_le h⟩]
  exact least hF

/-! ## Controls for the certificate -/

/-- The library's proof uses the axiom of choice. -/
theorem erase_length {α : Type} [BEq α] [LawfulBEq α] {w : α} : ∀ {l : List α}, w ∈ l →
    (l.erase w).length + 1 = l.length
  | a :: l, h => by
    cases e : a == w with
    | true => rw [eq_of_beq e, List.erase_cons_head]; rfl
    | false =>
      have ne : w ≠ a := fun h => by rw [h, beq_self_eq_true] at e; cases e
      rw [List.erase_cons_tail (by rw [e]; exact Bool.false_ne_true), List.length_cons, List.length_cons,
        erase_length ((List.mem_cons.mp h).resolve_left ne)]

/-- **A tail left out**: without any one of its tails the list for one to five fields fails. -/
theorem without_one : ∀ k ≤ 5, ∀ w ∈ candidate k, passes ((candidate k).erase w) (targets k) (digits k) = false := by
  intro k hk w hw
  refine Bool.eq_false_iff.mpr fun h => ?_
  have h := passes_iff.mp h
  have hk' : (digits k).length = k := List.length_finRange
  have hd : targets k = (seqs (digits k) (digits k).length).filter fun t =>
      decide (t.length ≤ 1) || decide (t.length < (digits k).length) := by
    rw [hk']; rfl
  rw [hd] at h
  have h : low (digits k).length ≤ _ := h.length (List.nodup_finRange k)
  rw [hk'] at h
  have same : ∀ k : Fin 6, (candidate k).length = low k := by decide +kernel
  have same : (candidate k).length = low k := same ⟨k, Nat.lt_succ_of_le hk⟩
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_succ_le (Nat.le_of_eq ((erase_length hw).trans same))) h)

/-- **A tail written twice** doesn't make up for another one, and does no harm beside all of them. -/
theorem written_twice : (candidate 3).length = 5 ∧
    (∀ w ∈ candidate 3, ∀ w' ∈ candidate 3, passes (w' :: (candidate 3).erase w) (targets 3) (digits 3) =
      decide (w = w')) ∧
    ∀ w ∈ candidate 3, passes (w :: candidate 3) (targets 3) (digits 3) = true := by decide +kernel

/-- **One field left.** The empty tail is the field's tail up to this field, so the first half of the condition holds
without the field. Only the second half, for its value, asks for a tail with it. -/
theorem single : (∀ t ∈ targets 1, ∀ m ∈ digits 1, ∃ w ∈ ([[]] : List (List (Fin 1))), without m w = without m t) ∧
    passes [[]] (targets 1) (digits 1) = false ∧ passes (candidate 1) (targets 1) (digits 1) = true := by decide +kernel

/-! ## Controls with programs -/

section Programs

open REP29Three

/-- The candidate, but nothing for the last field when one is left. -/
def forgetful : Patterns := fun k => if k = 1 then [[]] else candidate k

/-- What a client can tell apart, some order tells apart. -/
theorem not_clients {d : Tm [] Fields} {e e' : Piece} {o : Order} (h : ¬ SameOn d e e' (order o.1 o.2)) :
    ¬ ∀ {b : Ty} (t : Tm [.shared .bit, .shared Fields] b), Agree (.letS d (.letS e t)) (.letS d (.letS e' t)) :=
  fun hc => h (order_of_clients hc o.1 o.2)

/-- The orders of the candidate that step REP29 doesn't have: all fields, in four ways. -/
def full : List Order := [([], [x₃, x₂, x₁]), ([x₁], [x₂, x₃]), ([x₂], [x₁, x₃]), ([x₃], [x₁, x₂])]

/-- **The last field needs its test.** Two pieces of step REP29 agree in the 15 other orders for three fields, and a
client tells them apart. -/
theorem single_needed : (family forgetful Fields).length = 15 ∧
    (∀ o ∈ family forgetful Fields, SameOn (shown .abc) (moreOne .abc) (moreTwo .abc) (order o.1 o.2)) ∧
    ¬ ∀ {b : Ty} (t : Tm [.shared .bit, .shared Fields] b),
      Agree (.letS (shown .abc) (.letS (moreOne .abc) t)) (.letS (shown .abc) (.letS (moreTwo .abc) t)) := by
  refine ⟨by decide +kernel, fun o ho => ?_, not_clients (o := ([x₁, x₂], [x₃])) fun h => ?_⟩
  · have key : ∀ o ∈ family forgetful Fields, o ∈ full ∨ o ∈ orders Fields ∧ o ≠ ([x₁, x₂], [x₃]) := by
      decide +kernel
    have rest : ∀ o ∈ full, sameWhole (shown .abc) (moreOne .abc) (moreTwo .abc) o.1 o.2 = true := by decide +kernel
    rcases key o ho with h | ⟨h, hn⟩
    · exact sameWhole_iff.mp (rest o h)
    · exact (only_ab_y_c o h).mpr hn
  · exact (only_ab_y_c _ (by decide +kernel)).mp h rfl

/-- **An order with every field is needed.** 14 of the 18 orders for three fields are among the 26 of step REP29, and four
ask for every field. For two pieces of step REP29 only the order `y, x₃, x₂, x₁` of the 18 sees what a client sees. -/
theorem full_needed : (∀ o ∈ family candidate Fields, o ∈ orders Fields ↔ o ∉ full) ∧
    (∀ o ∈ family candidate Fields, SameOn (pick .abc) (pickOne .abc) (pickTwo .abc) (order o.1 o.2) ↔
      o ≠ ([], [x₃, x₂, x₁])) ∧
    ¬ ∀ {b : Ty} (t : Tm [.shared .bit, .shared Fields] b),
      Agree (.letS (pick .abc) (.letS (pickOne .abc) t)) (.letS (pick .abc) (.letS (pickTwo .abc) t)) := by
  have key : ∀ o ∈ family candidate Fields, o ∈ full ∨ o ∈ orders Fields ∧ o ≠ ([], [x₂, x₁]) := by decide +kernel
  have rest : ∀ o ∈ full, sameWhole (pick .abc) (pickOne .abc) (pickTwo .abc) o.1 o.2 =
      !decide (o = ([], [x₃, x₂, x₁])) := by decide +kernel
  have out : ∀ o ∈ full, o ∉ orders Fields := by decide +kernel
  refine ⟨fun o ho => ⟨fun h hf => out o hf h, fun h => ((key o ho).resolve_left h).1⟩, fun o ho => ?_,
    not_clients (o := ([], [x₂, x₁])) fun h => (only_y_ba _ (by decide +kernel)).mp h rfl⟩
  rcases key o ho with h | ⟨h, hn⟩
  · rw [← sameWhole_iff, rest o h, Bool.not_eq_true', decide_eq_false_iff_not]
  · exact iff_of_true ((only_y_ba o h).mpr hn) fun e => out o (e ▸ List.mem_cons_self) h

end Programs

/-! ## Five fields, computed -/

section Five

/-- Five bits, `((x₁, x₂), (x₃, (x₄, x₅)))`. -/
abbrev Five : Ty := .pair (.pair Bit Bit) (.pair Bit (.pair Bit Bit))

/-- `x₁` and `x₂` wait for one coin and `x₂` shows it, `x₃` is another coin, and `x₄` and `x₅` wait for one of the two. -/
def env : Tm [] Five :=
  let s : Tm [.shared Bit, .shared Bit] Bit := .var (.there .here)
  let u : Tm [.shared Bit, .shared Bit] Bit := .var .here
  .letS toss (.letS toss (.pair (.pair (REP29Three.waits s) s) (.pair u (.pair (REP29Three.waits s) (REP29Three.waits u)))))

abbrev Piece : Type := Tm [.shared Five] Bit
def f₁ : Piece := .fst (.fst (.var .here))
def f₂ : Piece := .snd (.fst (.var .here))
def f₃ : Piece := .fst (.snd (.var .here))
def both (x y : Piece) : Piece := REP29Three.thenDo x (REP29Three.thenDo y (.lit false))

/-- **Two fields with one coin, in either order**: no client sees a difference. -/
theorem swap_same : ∀ {b : Ty} (t : Tm [.shared .bit, .shared Five] b),
    Agree (.letS env (.letS (both f₁ f₂) t)) (.letS env (.letS (both f₂ f₁) t)) :=
  (decides_iff (Nat.le_of_ble_eq_true rfl)).mp (by decide +kernel)

/-- With two coins some client does. -/
theorem swap_differs : ¬ ∀ {b : Ty} (t : Tm [.shared .bit, .shared Five] b),
    Agree (.letS env (.letS (both f₂ f₃) t)) (.letS env (.letS (both f₃ f₂) t)) := fun h =>
  absurd ((decides_iff (Nat.le_of_ble_eq_true rfl)).mpr h) (by decide +kernel)

end Five

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.enough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms enough
/-- info: 'Cleap.Trace.Obs.FieldsEnv.family_meets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms family_meets
/-- info: 'Cleap.Trace.Obs.FieldsEnv.least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms least
/-- info: 'Cleap.Tests.REP46Five.candidate_passes' depends on axioms: [propext] -/
#guard_msgs in #print axioms candidate_passes
/-- info: 'Cleap.Tests.REP46Five.candidate_covers' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms candidate_covers
/-- info: 'Cleap.Tests.REP46Five.candidate_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms candidate_iff
/-- info: 'Cleap.Tests.REP46Five.counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms counts
/-- info: 'Cleap.Tests.REP46Five.candidate_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms candidate_least
/-- info: 'Cleap.Tests.REP46Five.without_one' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms without_one
/-- info: 'Cleap.Tests.REP46Five.single_needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms single_needed
/-- info: 'Cleap.Tests.REP46Five.full_needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms full_needed
/-- info: 'Cleap.Tests.REP46Five.swap_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms swap_same

end Cleap.Tests.REP46Five
