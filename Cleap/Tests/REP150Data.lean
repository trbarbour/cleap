import Cleap.Bridge.REP150Kinds
import Cleap.Bridge.REP150Learn

/-!
# Cleap.Tests.REP150Data: the start of the search for one list of three fields (step REP150)

doc/TASK-LEAN-AFTER-1314.md; results in doc/reports/REPORT-REP150.md. The fields are `0` to `5`. A table lacks `0, 1, 2` and one
other list. `S₆` numbers the words. `right`: whether the kernel accepts a part of a course. `refuted`: a course whose parts are all
right leaves no table. The courses are in `REP150One` to `REP150Five`.
-/

namespace Cleap.Tests.REP150

open Cleap.Trace.Obs.FieldsEnv Reuse Open.Learn

/-- The setup: all words of six letters. -/
def S₆ : Setup := setup 6 6 [326, 65, 16, 5, 2, 1] 1957

theorem good₆ : S₆.Good := setup_good (by decide +kernel)

/-- Whether a part of a course is right. -/
noncomputable abbrev right (C : Course) (i : Nat) : Bool := C.check S₆ 11 13 i

/-- What else is asked of a course: the renamings only exchange the absent lists, and one lesson is empty. -/
def sound (C : Course) : Bool :=
  apart S₆.xs C.gone && C.turns.all (fair S₆.xs C.gone) && (told C.parts).any List.isEmpty

/-- **A course refutes its two lists.** -/
theorem refuted {C : Course} (h : sound C = true) (hp : ∀ i < C.parts.length, right C i = true) (ws : List Absent.Word) :
    ¬ Lacks ws C.gone (List.range 6) := by
  obtain ⟨h, h₃⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  exact none_left good₆ (by decide) h₁ h₂ hp h₃

end Cleap.Tests.REP150
