import Cleap.Bridge.REP151Open
import Cleap.Tests.REP150Data
import Cleap.Tests.REP151Data

/-!
# Cleap.Tests.REP151Six: words that no table has if it lacks `0, 1, 2` and a list of five fields (step REP151)

doc/TASK-LEAN-AFTER-1314.md; results in doc/reports/REPORT-REP151.md. The fields are `0` to `5`. A table lacks `0, 1, 2` and one list of
the fields `0` to `4`, in any order: 120 lists. A lesson is a set of words that no such table has together, whatever the list is.

* `lessons`: 93 lessons, from the module `REP151Data`. **`lesson_dead`**: they are right. The kernel checks one search for each.
-/

namespace Cleap.Tests.REP151

open Cleap.Trace.Obs.FieldsEnv Reuse Open
open Absent (Word)
open REP150 (S₆ good₆)

set_option Elab.async false
set_option maxRecDepth 100000

/-- The lists that end with an empty one. -/
def parted {β : Type} : List (List β) → List (List β) → List (List (List β))
  | [], _ => []
  | [] :: ws, l => l.reverse :: parted ws []
  | w :: ws, l => parted ws (w :: l)

/-- **The lessons**: their words. -/
def lessons : List (List Word) := parted (split letters []) []

/-- The lists of the fields 0 to 4. -/
def longs : List Word := S₆.words.filter fun w => Nat.beq w.length 5 && w.all (Nat.blt · 5)

/-- Their bits. -/
noncomputable def open₅ : Nat := longs.foldr (fun w s => Nat.lor (bit (code S₆ w)) s) 0

/-- Whether a search refutes a lesson. -/
noncomputable def right (l : List Word) (cs : List Nat) : Bool := Pair.refuted S₆ 11 [0, 1, 2] open₅ (l.map (code S₆)) cs

/-- Whether each lesson has a search that refutes it. -/
noncomputable def rights : List (List Word) → List (List Nat) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | l :: ls, c :: cs => right l c && rights ls cs

theorem longs_apart : (longs.all fun q => Learn.apart S₆.xs [[0, 1, 2], q]) = true := by decide +kernel

/-- The words of the lessons are words of different fields, and each lacks a field of `0, 1, 2`. -/
def tidy (w : Word) : Bool := decide (w.Nodup) && w.all (Nat.blt · 6) && !(w.contains 0 && (w.contains 1 && w.contains 2))

theorem lessons_tidy : (lessons.all (·.all tidy)) = true := by decide +kernel

/-- **The kernel accepts all searches.** -/
theorem lessons_right : rights lessons (Learn.cut steps []) = true := by decide +kernel

theorem right_of : ∀ {ls : List (List Word)} {cs : List (List Nat)}, rights ls cs = true → ∀ l ∈ ls, ∃ c, right l c = true
  | [], _, _ => nofun
  | _ :: _, [], h => nomatch h
  | _ :: _, c :: _, h => fun x hx => by
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨c, h₁⟩
    · exact right_of h₂ x hx

theorem open_bit {q : Word} (hq : q ∈ longs) : open₅.testBit (S₆.code q) = true := by
  unfold open₅
  generalize longs = ls at hq
  induction ls with
  | nil => cases hq
  | cons w ls ih =>
    refine lor_bit.mpr ?_
    rcases List.mem_cons.mp hq with rfl | hq
    · exact .inl (bit_iff.mpr code_eq.symm)
    · exact .inr (ih hq)

/-- **No table that lacks `0, 1, 2` and a list of the fields 0 to 4 has all words of a lesson.** -/
theorem lesson_dead {l : List Word} (hl : l ∈ lessons) {q : Word} (hq : q ∈ longs) {ws : List Word}
    (S : Lacks ws [[0, 1, 2], q] (List.range 6)) : ¬ ∀ w ∈ l, w ∈ ws := by
  obtain ⟨c, hc⟩ := right_of lessons_right l hl
  refine fun hw => Pair.refuted_sound good₆ S (by decide) (List.all_eq_true.mp longs_apart q hq) hc (open_bit hq) fun v hv h => ?_
  obtain ⟨w, hw', e⟩ := List.mem_map.mp h
  have t := List.all_eq_true.mp (List.all_eq_true.mp lessons_tidy l hl) w hw'
  obtain ⟨t, _⟩ := Bool.and_eq_true_iff.mp t
  obtain ⟨n, o⟩ := Bool.and_eq_true_iff.mp t
  have mw : w ∈ S₆.words := word_of good₆ (by decide) (of_decide_eq_true n) fun x hx =>
    List.mem_range.mpr (Nat.blt_eq.mp (List.all_eq_true.mp o x hx))
  exact code_inj good₆ mw hv (code_eq.symm.trans e) ▸ hw w hw'

end Cleap.Tests.REP151
