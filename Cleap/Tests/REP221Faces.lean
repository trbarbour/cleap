import Cleap.Tests.REP221Whole

/-!
# Cleap.Tests.REP221Faces: each face of the choice of step REP221 is possible alone

doc/trace/REP221.md; results in doc/reports/REPORT-REP221.md. `Cleap.Tests.REP221Whole` shows that one choice has no
table for seven fields. Here are tables for six fields that show why no single face is enough for that, and controls.

* **`faces_pass`**: for each of the seven faces there is a table that lacks the lists without this field, each in some
  order, and agrees with the two tight faces. `good` checks that: it counts the words of every demand.
* Controls. `seen_face`: the test of certificates accepts none for a face with an order that is possible. `loose_right`:
  if one of the tight faces isn't used for the tails without `0`, then one order is good for both faces. So the
  rejection needs both.
-/

namespace Cleap.Tests.REP221

open Cleap.Trace.Obs Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Rest Reuse Open Open.Full Bij Seven
open Absent (Word)
open REP150 (S₆ good₆)
open REP152 (Is)
open REP186 (rest_face rest_left)
open REP192 (wordOf words_at unpack)
open REP203 (tableOf ways)

set_option Elab.async false
set_option maxRecDepth 100000

/-! ## Each face alone -/

/-- Whether a table of the face `a` has just those tails without `1` or `2` that the tight faces have. `bs`: the tight
faces that are used. -/
noncomputable def agrees (a : Nat) (bs : List Nat) (T : Nat) : Bool := (List.range S₆.size).all fun n =>
  bs.all fun b => (((wordOf n).map (raise a)).contains b).or (Bool.rec (!has a b n) (has a b n) (Nat.testBit T n))

/-- The words of a table. -/
noncomputable def table (T : Nat) : List Word := Known.wordsOf wordOf S₆.size T

/-- Whether these are lists of different fields below `6`. -/
def clean (gone : List Word) : Bool := gone.all fun g => (decide g.Nodup).and (g.all (Nat.blt · 6))

/-- Whether this is a table of the face `a` that lacks the lists `gone`, and agrees with the tight faces `bs`. -/
noncomputable def good (a : Nat) (bs : List Nat) (gone : List Word) (T : Nat) : Bool :=
  (clean gone).and ((Known.stands S₆ wordOf gone T).and (agrees a bs T))

/-- **A face that is possible alone**: `T` is a table for six fields that lacks just the lists `gone`, and for its tails
without `b` in `bs` it says the same as the tight face without `b`. -/
def Passes (a : Nat) (bs : List Nat) (gone : List Word) (T : Nat) : Prop :=
  Lacks (table T) gone (List.range 6) ∧ ∀ w ∈ S₆.words, ∀ b ∈ bs, b ∉ w.map (raise a) →
    (w ∈ table T ↔ (tableOf side).testBit (S₆.code ((w.map (raise a)).map (lower b))) = true)

theorem good_sound {a : Nat} {gone : List Word} {T : Nat} {bs : List Nat}
    (h : good a bs gone T = true) : Passes a bs gone T := by
  obtain ⟨c, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨t, h⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨Known.stands_sound good₆ (by decide) (fun g hg => ?_) words_at (by decide +kernel) t, fun w hw b hb no => ?_⟩
  · obtain ⟨n, o⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp c g hg)
    exact ⟨of_decide_eq_true n, fun x hx => List.mem_range.mpr (Nat.blt_eq.mp (List.all_eq_true.mp o x hx))⟩
  · have lt := code_lt good₆ hw
    have e : wordOf (S₆.code w) = w := code_inj good₆ (List.mem_of_getElem? (words_at _ lt)) hw
        (Learn.code_at good₆ (words_at _ lt))
    have h := List.all_eq_true.mp (List.all_eq_true.mp h _ (List.mem_range.mpr lt)) b hb
    rw [e] at h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact (no (List.contains_iff_mem.mp h)).elim
    · have m : w ∈ table T ↔ T.testBit (S₆.code w) = true := (Known.mem_wordsOf good₆ words_at).trans (and_iff_right hw)
      have i : has a b (S₆.code w) = (tableOf side).testBit (S₆.code ((w.map (raise a)).map (lower b))) := by
        show (!((wordOf (S₆.code w)).map (raise a)).contains b).and _ = _
        rw [e]
        cases k : (w.map (raise a)).contains b with
        | true => exact (no (List.contains_iff_mem.mp k)).elim
        | false => rfl
      rw [m, ← i]
      replace h : (Bool.rec (!has a b (S₆.code w)) (has a b (S₆.code w)) (T.testBit (S₆.code w)) : Bool) = true := h
      cases k : T.testBit (S₆.code w) with
      | true => rw [k] at h; exact ⟨fun _ => h, fun _ => rfl⟩
      | false => rw [k] at h; exact ⟨nofun, fun c => by rw [c] at h; cases h⟩

/-- The lists `gone` as the face without `a` names them. -/
def lowered' (a : Nat) (gone : List Word) : List Word := gone.map (List.map (lower a))

/-- Whether these tables are right. -/
noncomputable def rightFaces (l : List (Nat × List Word × Nat)) : Bool := l.all fun f => good f.1 [1, 2]
    (lowered' f.1 f.2.1) f.2.2

theorem right_faces₁ : rightFaces (faces.take 2) = true := by decide +kernel
theorem right_faces₂ : rightFaces (faces.drop 2) = true := by decide +kernel

/-- **The five tables are right.** -/
theorem right_faces : ∀ f ∈ faces, good f.1 [1, 2] (lowered' f.1 f.2.1) f.2.2 = true := fun f hf => by
  rw [← List.take_append_drop 2 faces] at hf
  exact (List.mem_append.mp hf).elim (List.all_eq_true.mp right_faces₁ f) (List.all_eq_true.mp right_faces₂ f)

/-- The tight table is one that lacks no list, and for both tight faces it has the tails that the other one gives. -/
theorem right_tight : (good 1 [2] [] (tableOf side) && good 2 [1] [] (tableOf side)) = true := by decide +kernel

/-- The fields of the lists that lack `a`, as they are in `Choice`. -/
def lacking (a : Nat) : List Word := [[0, 1, 2, 4, 6], [0, 1, 2, 5, 6], [0, 1, 2, 5],
    [1, 2, 3, 4, 5]].filter fun r => !r.contains a

/-- Whether the second lists are orders of the first. -/
def orders : List Word → List Word → Bool
  | [], [] => true
  | r :: rs, s :: ss => s.isPerm r && orders rs ss
  | _, _ => false

/-- **Each of the seven faces is possible alone**: it has a table that lacks the lists without this field, each in some
order, and that agrees with the tight faces. For the tight ones it is `side`. -/
theorem faces_pass : ∀ a < 7, ∃ gone T, orders (lacking a) gone = true ∧
    Passes a ([1, 2].filter fun b => !Nat.beq a b) (lowered' a gone) T := fun a ha => by
  have five : (List.range 7).all (fun a => Nat.beq a 1 || Nat.beq a 2 || faces.any fun f => Nat.beq f.1 a && orders
      (lacking a) f.2.1) = true := by
    decide +kernel
  obtain ⟨t₁, t₂⟩ := Bool.and_eq_true_iff.mp right_tight
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp five a (List.mem_range.mpr ha)) with h | h
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · obtain rfl := Nat.eq_of_beq_eq_true h
      exact ⟨[], tableOf side, by decide +kernel, good_sound t₁⟩
    · obtain rfl := Nat.eq_of_beq_eq_true h
      exact ⟨[], tableOf side, by decide +kernel, good_sound t₂⟩
  · obtain ⟨f, hf, h⟩ := List.any_eq_true.mp h
    obtain ⟨e, o⟩ := Bool.and_eq_true_iff.mp h
    obtain rfl := Nat.eq_of_beq_eq_true e
    have g := right_faces f hf
    have n : (faces.all fun f => decide (([1, 2].filter fun b => !Nat.beq f.1 b) = [1, 2])) = true := by decide +kernel
    rw [of_decide_eq_true (List.all_eq_true.mp n f hf)]
    exact ⟨f.2.1, f.2.2, o, good_sound g⟩

/-! ## Controls -/

/-- **The test accepts a face that is possible**: with an order of the list that the face without `0` allows, it has no
certificate at all, whatever is tried. So a certificate says something. -/
theorem seen_face (cs : List Nat) : Known.refutes S₆ wordOf tails0 [[3, 4, 0, 1, 2]] cs = false := by
  cases h : Known.refutes S₆ wordOf tails0 [[3, 4, 0, 1, 2]] cs with
  | false => rfl
  | true =>
  have g : good 0 [1, 2] [[3, 4, 0, 1, 2]] (faces.head!).2.2 = true := right_faces _ (.head _)
  have b : (tails0.all fun n => (Nat.blt n S₆.size).and (Nat.testBit (faces.head!).2.2 n)) = true := by decide +kernel
  refine (Known.refutes_sound good₆ (by decide) (good_sound g).1 (by decide) words_at (fun n hn => ?_) h).elim
  obtain ⟨lt, b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp b n hn)
  have a := words_at n (Nat.blt_eq.mp lt)
  exact (Known.mem_wordsOf good₆ words_at).mpr ⟨List.mem_of_getElem? a, by rw [Learn.code_at good₆ a]; exact b⟩

/-- **Both tight faces are needed.** Each entry of `loose` has one order of `0, 1, 2, 5` and of `1, 2, 3, 4, 5` that is
good for the face without `6`, and also for the face without `0` if only one of the two tight faces is used there. -/
theorem loose_right : (loose.all fun l => good 0 [l.1] [down (l.2.2.1.getD 1 [])] l.2.1 && good 6 [1,
    2] l.2.2.1 l.2.2.2) = true := by
  decide +kernel

end Cleap.Tests.REP221

/-! ## Axioms -/

/-- info: 'Cleap.Tests.REP221.good_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP221.good_sound
/-- info: 'Cleap.Tests.REP221.right_faces' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP221.right_faces
/-- info: 'Cleap.Tests.REP221.right_tight' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP221.right_tight
/-- info: 'Cleap.Tests.REP221.faces_pass' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP221.faces_pass
/-- info: 'Cleap.Tests.REP221.seen_face' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP221.seen_face
/-- info: 'Cleap.Tests.REP221.loose_right' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP221.loose_right
