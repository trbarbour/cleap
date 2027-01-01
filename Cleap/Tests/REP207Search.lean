import Cleap.Tests.REP207Part6
import Cleap.Tests.REP207Part7
import Cleap.Bridge.REP191Pair

/-!
# Cleap.Tests.REP207Search: what the certificates say (step REP207)

doc/trace/REP207.md. **`all_told`**: all lessons hold. **`searched_none`**: 40 of them have no words, so there is no table without
`0, 1, 2, 3, 4` and one of their lists.
-/

namespace Cleap.Tests.REP207

open Cleap.Trace.Obs.FieldsEnv Two
open Absent (Word)
open REP150 (S₆)
open REP194 (wordOf)

set_option Elab.async false
set_option maxRecDepth 100000

/-- **All lessons hold.** -/
theorem all_told : ∀ i < 31717, (course data sets).Told i :=
  more sets_ done138 <| more sets_ done137 <| more sets_ done136 <| more sets_ done135 <|
  more sets_ done134 <| more sets_ done133 <| more sets_ done132 <| more sets_ done131 <| more sets_ done130 <|
  more sets_ done129 <| more sets_ done128 <| more sets_ done127 <| more sets_ done126 <| more sets_ done125 <|
  more sets_ done124 <| more sets_ done123 <| more sets_ done122 <| more sets_ done121 <| more sets_ done120 <|
  more sets_ done119 <| more sets_ done118 <| more sets_ done117 <| more sets_ done116 <| more sets_ done115 <|
  more sets_ done114 <| more sets_ done113 <| more sets_ done112 <| more sets_ done111 <| more sets_ done110 <|
  more sets_ done109 <| more sets_ done108 <| more sets_ done107 <| more sets_ done106 <| more sets_ done105 <|
  more sets_ done104 <| more sets_ done103 <| more sets_ done102 <| more sets_ done101 <| more sets_ done100 <|
  more sets_ done99 <| more sets_ done98 <| more sets_ done97 <| more sets_ done96 <| more sets_ done95 <|
  more sets_ done94 <| more sets_ done93 <| more sets_ done92 <| more sets_ done91 <| more sets_ done90 <|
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

/-- The orders that are refuted, each with the lesson that says so. -/
def roots : List (Nat × Word) := [
  (438, [0, 1, 2, 3, 4]), (673, [0, 1, 2, 4, 3]), (1142, [0, 1, 3, 2, 4]), (2031, [0, 1, 3, 4, 2]), (2906, [0, 2, 3, 1, 4]),
  (3082, [0, 2, 3, 4, 1]), (4389, [0, 2, 4, 1, 3]), (5713, [0, 2, 4, 3, 1]), (7788, [0, 3, 2, 1, 4]), (8902, [0, 3, 2, 4, 1]),
  (9779, [0, 3, 4, 1, 2]), (10491, [0, 3, 4, 2, 1]), (11757, [0, 4, 3, 2, 1]), (13829, [1, 0, 2, 4, 3]), (14288, [1, 0, 4, 3, 2]),
  (14381, [1, 2, 3, 4, 0]), (14987, [1, 2, 4, 0, 3]), (18079, [1, 2, 4, 3, 0]), (18269, [1, 3, 0, 4, 2]), (18720, [1, 3, 2, 4, 0]),
  (19479, [1, 3, 4, 2, 0]), (20558, [1, 4, 0, 3, 2]), (21055, [1, 4, 2, 0, 3]), (21776, [1, 4, 2, 3, 0]), (22292, [1, 4, 3, 0, 2]),
  (22693, [1, 4, 3, 2, 0]), (22878, [2, 1, 4, 3, 0]), (24008, [2, 3, 4, 0, 1]), (24458, [2, 3, 4, 1, 0]), (24710, [2, 4, 0, 3, 1]),
  (25252, [2, 4, 1, 3, 0]), (25739, [2, 4, 3, 0, 1]), (26071, [2, 4, 3, 1, 0]), (26504, [3, 4, 1, 2, 0]), (27037, [3, 4, 2, 0, 1]),
  (27237, [3, 4, 2, 1, 0]), (30883, [4, 1, 2, 3, 0]), (31047, [4, 1, 3, 2, 0]), (31367, [4, 2, 3, 1, 0]), (31716, [4, 3, 2, 1, 0])]

/-- The lists alone. -/
def searched : List Word := roots.map (·.2)

theorem roots_right : (roots.all fun r => Nat.blt r.1 31717 && ((course data sets).words r.1).isEmpty &&
    ((course data sets).lists r.1).any fun q => Absent.same (wordOf q) r.2) = true := by decide +kernel

/-- **There is no table for six fields that lacks just `0, 1, 2, 3, 4` and one of these.** -/
theorem searched_none : ∀ u ∈ searched, Refuted 5 u := fun _ hu ws S => by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
  obtain ⟨h, h₃⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp roots_right r hr)
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h₃
  refine all_told r.1 (Nat.blt_eq.mp h₁) q hq ws ?_ fun w hw => ?_
  · show Lacks ws [List.range 5, wordOf q] (List.range 6)
    rw [Absent.same_iff.mp e]; exact S
  · rw [List.isEmpty_iff.mp h₂] at hw; cases hw

end Cleap.Tests.REP207
