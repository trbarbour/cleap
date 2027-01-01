import Cleap.Tests.REP194Part6
import Cleap.Tests.REP194Part7
import Cleap.Bridge.REP191Pair

/-!
# Cleap.Tests.REP194Search: what the certificates say (step REP194)

doc/trace/REP194.md. **`all_told`**: all lessons hold. **`searched_none`**: 58 of them have no words, so there is no table without `0, 1, 2`
and one of their lists.
-/

namespace Cleap.Tests.REP194

open Cleap.Trace.Obs.FieldsEnv Two
open Absent (Word)
open REP150 (S₆)

set_option Elab.async false
set_option maxRecDepth 100000

/-- **All lessons hold.** -/
theorem all_told : ∀ i < 11871, (course data sets).Told i :=
  more sets_ done93 <| more sets_ done92 <| more sets_ done91 <| more sets_ done90 <|
  more sets_ done89 <| more sets_ done88 <| more sets_ done87 <| more sets_ done86 <| more sets_ done85 <|
  more sets_ done84 <| more sets_ done83 <| more sets_ done82 <| more sets_ done81 <| more sets_ done80 <|
  more sets_ done79 <| more sets_ done78 <| more sets_ done77 <| more sets_ done76 <| more sets_ done75 <|
  more sets_ done74 <| more sets_ done73 <| more sets_ done72 <| more sets_ done71 <| more sets_ done70 <|
  more sets_ done69 <| more sets_ done68 <| more sets_ done67 <| more sets_ done66 <| more sets_ done65 <|
  more sets_ done64 <| more sets_ done63 <| more sets_ done62 <| more sets_ done61 <| more sets_ done60 <|
  more sets_ done59 <| more sets_ done58 <| more sets_ done57 <| more sets_ done56 <| more sets_ done55 <|
  more sets_ done54 <| more sets_ done53 <| more sets_ done52 <| more sets_ done51 <| more sets_ done50 <|
  more sets_ done49 <| more sets_ done48 <| more sets_ done47 <| more sets_ done46 <| more sets_ done45 <|
  more sets_ done44 <| more sets_ done43 <| more sets_ done42 <| more sets_ done41 <| more sets_ done40 <|
  more sets_ done39 <| more sets_ done38 <| more sets_ done37 <| more sets_ done36 <| more sets_ done35 <|
  more sets_ done34 <| more sets_ done33 <| more sets_ done32 <| more sets_ done31 <| more sets_ done30 <|
  more sets_ done29 <| more sets_ done28 <| more sets_ done27 <| more sets_ done26 <| more sets_ done25 <|
  more sets_ done24 <| more sets_ done23 <| more sets_ done22 <| more sets_ done21 <| more sets_ done20 <|
  more sets_ done19 <| more sets_ done18 <| more sets_ done17 <| more sets_ done16 <| more sets_ done15 <|
  more sets_ done14 <| more sets_ done13 <| more sets_ done12 <| more sets_ done11 <| more sets_ done10 <|
  more sets_ done9 <| more sets_ done8 <| more sets_ done7 <| more sets_ done6 <| more sets_ done5 <|
  more sets_ done4 <| more sets_ done3 <| more sets_ done2 <| more sets_ done1 <| more sets_ done0 <| nofun

/-- The lists with five fields that are refuted, each with the lesson that says so. -/
def roots : List (Nat × Word) := [
  (632, [0, 1, 3, 2, 4]), (1116, [0, 1, 3, 4, 2]), (1717, [0, 2, 1, 3, 4]), (2224, [0, 2, 3, 1, 4]), (2577, [0, 2, 3, 4, 1]),
  (3196, [0, 2, 3, 4, 5]), (3482, [0, 3, 1, 2, 4]), (3568, [0, 3, 1, 4, 2]), (4068, [0, 3, 1, 4, 5]), (4161, [0, 3, 2, 1, 4]),
  (4276, [0, 3, 2, 4, 1]), (4670, [0, 3, 2, 4, 5]), (4944, [0, 3, 4, 1, 5]), (5084, [0, 3, 4, 2, 1]), (5317, [0, 3, 4, 2, 5]),
  (5475, [0, 3, 4, 5, 1]), (5622, [0, 3, 4, 5, 2]), (6014, [1, 0, 2, 3, 4]), (6218, [1, 0, 3, 2, 4]), (6350, [1, 2, 3, 0, 4]),
  (6552, [1, 2, 3, 4, 0]), (6962, [1, 2, 3, 4, 5]), (7178, [1, 3, 0, 2, 4]), (7462, [1, 3, 0, 4, 5]), (7611, [1, 3, 2, 0, 4]),
  (7696, [1, 3, 2, 4, 0]), (7993, [1, 3, 2, 4, 5]), (8121, [1, 3, 4, 0, 5]), (8330, [1, 3, 4, 2, 0]), (8510, [1, 3, 4, 2, 5]),
  (8606, [1, 3, 4, 5, 0]), (8797, [2, 0, 3, 1, 4]), (9226, [2, 0, 3, 4, 5]), (9385, [2, 1, 3, 0, 4]), (9465, [2, 1, 3, 4, 0]),
  (9782, [2, 1, 3, 4, 5]), (9854, [2, 3, 0, 1, 4]), (10016, [2, 3, 0, 4, 5]), (10107, [2, 3, 1, 0, 4]), (10165, [2, 3, 1, 4, 0]),
  (10321, [2, 3, 1, 4, 5]), (10399, [2, 3, 4, 0, 5]), (10475, [2, 3, 4, 1, 5]), (10570, [2, 3, 4, 5, 0]), (10687, [3, 0, 1, 2, 4]),
  (10929, [3, 0, 1, 4, 5]), (10984, [3, 0, 2, 1, 4]), (11129, [3, 0, 2, 4, 5]), (11197, [3, 0, 4, 1, 5]), (11278, [3, 0, 4, 2, 5]),
  (11386, [3, 1, 0, 4, 5]), (11449, [3, 1, 2, 0, 4]), (11578, [3, 1, 2, 4, 5]), (11614, [3, 1, 4, 0, 5]), (11686, [3, 2, 0, 4, 5]),
  (11793, [3, 2, 1, 0, 4]), (11841, [3, 2, 1, 4, 5]), (11870, [3, 2, 4, 0, 5])]

/-- The lists alone. -/
def searched : List Word := roots.map (·.2)

theorem roots_right : (roots.all fun r => Nat.blt r.1 11871 && ((course data sets).words r.1).isEmpty &&
    ((course data sets).lists r.1).any fun q => Absent.same (wordOf q) r.2) = true := by decide +kernel

/-- **There is no table for six fields that lacks just `0, 1, 2` and one of these.** -/
theorem searched_none : ∀ u ∈ searched, Refuted 3 u := fun _ hu ws S => by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
  obtain ⟨h, h₃⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp roots_right r hr)
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h₃
  refine all_told r.1 (Nat.blt_eq.mp h₁) q hq ws ?_ fun w hw => ?_
  · show Lacks ws [[0, 1, 2], wordOf q] (List.range 6)
    rw [Absent.same_iff.mp e]; exact S
  · rw [List.isEmpty_iff.mp h₂] at hw; cases hw

end Cleap.Tests.REP194
