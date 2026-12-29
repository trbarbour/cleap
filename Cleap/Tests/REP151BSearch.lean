import Cleap.Bridge.REP151BOpen
import Cleap.Tests.REP150Data
import Cleap.Tests.REP151BData

/-!
# Cleap.Tests.REP151BSearch: what the kernel checks of the searches (step REP151B)

doc/trace/REP151B.md; results in doc/reports/REPORT-REP151B.md. `right`: whether a search refutes a lesson of `REP151BData` for the lists
that the lesson says. `piece`: the same for a part of the lessons. The modules `REP151BSearch0` and `REP151BSearch1` have the parts.
-/

namespace Cleap.Tests.REP151B

open Cleap.Trace.Obs.FieldsEnv Reuse Open
open Absent (Word)
open REP150 (S₆ good₆)

set_option Elab.async false
set_option maxRecDepth 100000

/-- The words over seven fields. -/
def S₇ : Setup := setup 7 7 [1957, 326, 65, 16, 5, 2, 1] 13700

theorem good₇ : S₇.Good := setup_good (by decide +kernel)

/-! ## The searches -/

/-- All orders of some fields. -/
noncomputable def orders (l : Word) : List Word := List.rec [[]] (fun x _ gs => gs.flatMap (ins x)) l

/-- The lists that an absent list can be. -/
noncomputable def candidates (Z : Setup) (a : Known) : Nat :=
  Bool.rec (motive := fun _ => Nat) (List.rec 0 (fun w _ s => Nat.lor (bit (code Z w)) s) (orders a.2)) (bit (code Z a.2)) a.1

/-- Whether a search refutes each lesson for these lists. -/
noncomputable def right (Z : Setup) (k : Nat) (os : List Nat) (l : List (List Nat × List Nat)) : Bool :=
  List.rec true (fun x _ r => Bool.rec false r (Several.refuted₁ Z (Tree.build k Z.words) os x.1 x.2)) l

/-- Whether a search refutes each lesson. -/
noncomputable def rights (Z : Setup) (k : Nat) (l : Lessons Nat) : Bool :=
  List.rec true (fun x _ r => Bool.rec false r (right Z k (x.1.map (candidates Z)) x.2)) l

/-- Whether a search refutes each lesson of a part. The kernel needs less memory for one part at a time. -/
noncomputable abbrev piece (Z : Setup) (k i n : Nat) (l : Lessons Nat) : Bool := rights Z k ((l.drop i).take n)

/-- The lessons over seven fields, with the numbers of the words. -/
noncomputable def sevenCodes : Lessons Nat := seven.map fun x => (x.1, x.2.map fun y => (y.1.map (code S₇), y.2))

end Cleap.Tests.REP151B
