import Cleap.Tests.REP205Part11
import Cleap.Tests.REP205Part12
import Cleap.Bridge.REP191Pair

/-!
# Cleap.Tests.REP205Search: what the certificates say (step REP205)

doc/trace/REP205.md. **`all_told`**: all lessons hold. **`searched_none`**: 116 of them have no words, so there is no table without `0, 1, 2, 3`
and one of their lists.
-/

namespace Cleap.Tests.REP205

open REP194 (lessonAt allMatch nth numbers unpack)

open Cleap.Trace.Obs.FieldsEnv Two
open Absent (Word)
open REP150 (S₆)
open REP194 (wordOf)

set_option Elab.async false
set_option maxRecDepth 100000

/-- **All lessons hold.** -/
theorem all_told : ∀ i < 21165, (course data sets).Told i :=
  more sets_ done179 <| more sets_ done178 <| more sets_ done177 <| more sets_ done176 <| more sets_ done175 <|
  more sets_ done174 <| more sets_ done173 <| more sets_ done172 <| more sets_ done171 <| more sets_ done170 <|
  more sets_ done169 <| more sets_ done168 <| more sets_ done167 <| more sets_ done166 <| more sets_ done165 <|
  more sets_ done164 <| more sets_ done163 <| more sets_ done162 <| more sets_ done161 <| more sets_ done160 <|
  more sets_ done159 <| more sets_ done158 <| more sets_ done157 <| more sets_ done156 <| more sets_ done155 <|
  more sets_ done154 <| more sets_ done153 <| more sets_ done152 <| more sets_ done151 <| more sets_ done150 <|
  more sets_ done149 <| more sets_ done148 <| more sets_ done147 <| more sets_ done146 <| more sets_ done145 <|
  more sets_ done144 <| more sets_ done143 <| more sets_ done142 <| more sets_ done141 <| more sets_ done140 <|
  more sets_ done139 <| more sets_ done138 <| more sets_ done137 <| more sets_ done136 <| more sets_ done135 <|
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

/-- The lists with five fields that are refuted, each with the lesson that says so. -/
def roots : List (Nat × Word) := [
  (15965, [0, 1, 2, 4, 5]), (16050, [0, 1, 3, 4, 5]), (16102, [0, 1, 4, 2, 5]), (16156, [0, 1, 4, 3, 5]), (16218, [0, 1, 4, 5, 2]),
  (16247, [0, 1, 4, 5, 3]), (16321, [0, 2, 1, 4, 5]), (16372, [0, 2, 4, 1, 5]), (16441, [0, 2, 4, 3, 5]), (16488, [0, 2, 4, 5, 1]),
  (16552, [0, 2, 4, 5, 3]), (16606, [0, 3, 1, 4, 5]), (16663, [0, 3, 2, 4, 5]), (16716, [0, 3, 4, 1, 5]), (16781, [0, 3, 4, 2, 5]),
  (16833, [0, 3, 4, 5, 1]), (16882, [0, 3, 4, 5, 2]), (16918, [0, 4, 1, 2, 5]), (16964, [0, 4, 1, 3, 5]), (17003, [0, 4, 1, 5, 2]),
  (17031, [0, 4, 1, 5, 3]), (17079, [0, 4, 2, 1, 5]), (17116, [0, 4, 2, 3, 5]), (17163, [0, 4, 2, 5, 1]), (17196, [0, 4, 3, 1, 5]),
  (17262, [0, 4, 3, 2, 5]), (17297, [0, 4, 3, 5, 1]), (17350, [0, 4, 3, 5, 2]), (17399, [0, 4, 5, 3, 1]), (17453, [0, 4, 5, 3, 2]),
  (17506, [1, 0, 2, 4, 5]), (17549, [1, 0, 3, 4, 5]), (17591, [1, 0, 4, 2, 5]), (17644, [1, 0, 4, 3, 5]), (17705, [1, 0, 4, 5, 2]),
  (17751, [1, 2, 0, 4, 5]), (17802, [1, 2, 3, 4, 5]), (17853, [1, 2, 4, 0, 5]), (17893, [1, 2, 4, 3, 5]), (17933, [1, 2, 4, 5, 0]),
  (17961, [1, 3, 0, 4, 5]), (17998, [1, 3, 2, 4, 5]), (18042, [1, 3, 4, 0, 5]), (18083, [1, 3, 4, 2, 5]), (18133, [1, 3, 4, 5, 0]),
  (18167, [1, 3, 4, 5, 2]), (18217, [1, 4, 0, 2, 5]), (18263, [1, 4, 0, 3, 5]), (18321, [1, 4, 0, 5, 2]), (18373, [1, 4, 2, 0, 5]),
  (18406, [1, 4, 2, 3, 5]), (18465, [1, 4, 2, 5, 0]), (18504, [1, 4, 3, 0, 5]), (18541, [1, 4, 3, 2, 5]), (18601, [1, 4, 3, 5, 0]),
  (18652, [1, 4, 5, 2, 0]), (18705, [1, 4, 5, 3, 0]), (18744, [2, 0, 1, 4, 5]), (18800, [2, 0, 3, 4, 5]), (18837, [2, 0, 4, 1, 5]),
  (18886, [2, 0, 4, 3, 5]), (18944, [2, 0, 4, 5, 1]), (18965, [2, 1, 3, 4, 5]), (19006, [2, 1, 4, 0, 5]), (19033, [2, 1, 4, 3, 5]),
  (19068, [2, 1, 4, 5, 0]), (19115, [2, 3, 0, 4, 5]), (19150, [2, 3, 1, 4, 5]), (19204, [2, 3, 4, 0, 5]), (19241, [2, 3, 4, 1, 5]),
  (19288, [2, 3, 4, 5, 0]), (19336, [2, 3, 4, 5, 1]), (19381, [2, 4, 0, 1, 5]), (19426, [2, 4, 0, 3, 5]), (19470, [2, 4, 0, 5, 1]),
  (19510, [2, 4, 1, 0, 5]), (19532, [2, 4, 1, 3, 5]), (19557, [2, 4, 1, 5, 0]), (19610, [2, 4, 3, 0, 5]), (19635, [2, 4, 3, 1, 5]),
  (19691, [2, 4, 3, 5, 0]), (19723, [2, 4, 5, 1, 0]), (19769, [2, 4, 5, 3, 0]), (19833, [3, 0, 1, 4, 5]), (19888, [3, 0, 2, 4, 5]),
  (19936, [3, 0, 4, 1, 5]), (19976, [3, 0, 4, 2, 5]), (20020, [3, 1, 0, 4, 5]), (20066, [3, 1, 2, 4, 5]), (20117, [3, 1, 4, 0, 5]),
  (20157, [3, 1, 4, 2, 5]), (20204, [3, 1, 4, 5, 0]), (20243, [3, 2, 0, 4, 5]), (20297, [3, 2, 1, 4, 5]), (20334, [3, 2, 4, 0, 5]),
  (20355, [3, 2, 4, 1, 5]), (20411, [3, 2, 4, 5, 0]), (20445, [3, 4, 0, 1, 5]), (20491, [3, 4, 0, 2, 5]), (20544, [3, 4, 1, 0, 5]),
  (20587, [3, 4, 1, 2, 5]), (20637, [3, 4, 1, 5, 0]), (20686, [3, 4, 2, 0, 5]), (20717, [3, 4, 2, 1, 5]), (20768, [4, 0, 1, 2, 5]),
  (20819, [4, 0, 1, 3, 5]), (20849, [4, 0, 2, 1, 5]), (20888, [4, 0, 3, 1, 5]), (20937, [4, 0, 3, 2, 5]), (20973, [4, 1, 0, 2, 5]),
  (21013, [4, 1, 2, 0, 5]), (21045, [4, 1, 3, 0, 5]), (21071, [4, 2, 0, 1, 5]), (21098, [4, 2, 1, 0, 5]), (21136, [4, 2, 3, 0, 5]),
  (21164, [4, 3, 1, 0, 5])]

/-- The lists alone. -/
def searched : List Word := roots.map (·.2)

theorem roots_right : (roots.all fun r => Nat.blt r.1 21165 && ((course data sets).words r.1).isEmpty &&
    ((course data sets).lists r.1).any fun q => Absent.same (wordOf q) r.2) = true := by decide +kernel

/-- **There is no table for six fields that lacks just `0, 1, 2, 3` and one of these.** -/
theorem searched_none : ∀ u ∈ searched, Refuted 4 u := fun _ hu ws S => by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
  obtain ⟨h, h₃⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp roots_right r hr)
  obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp h₃
  refine all_told r.1 (Nat.blt_eq.mp h₁) q hq ws ?_ fun w hw => ?_
  · show Lacks ws [[0, 1, 2, 3], wordOf q] (List.range 6)
    rw [Absent.same_iff.mp e]; exact S
  · rw [List.isEmpty_iff.mp h₂] at hw; cases hw

end Cleap.Tests.REP205
