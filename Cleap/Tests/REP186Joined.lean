import Cleap.Tests.REP186Tried0
import Cleap.Tests.REP186Tried1
import Cleap.Tests.REP186Tried2
import Cleap.Tests.REP186Tried3
import Cleap.Tests.REP186Search0
import Cleap.Tests.REP186Search1
import Cleap.Tests.REP186Search2
import Cleap.Tests.REP186Search3

/-!
# Cleap.Tests.REP186Joined: the parts of the kernel's checks as one (step REP186)

doc/trace/REP186.md.
-/

namespace Cleap.Tests.REP186

open Cleap.Trace.Obs.FieldsEnv Open.Several.Bare
open Absent (Word)

set_option Elab.async false
set_option maxRecDepth 100000

/-- Two parts of a list, one after the other. -/
theorem every_take {β : Type} {f : β → Bool} : ∀ {l : List β} {i n : Nat}, every f (l.take i) = true →
    every f ((l.drop i).take n) = true → every f (l.take (i + n)) = true
  | _, 0, _, _, b => by rw [Nat.zero_add]; exact b
  | [], _ + 1, _, _, _ => by rw [List.take_nil]; rfl
  | x :: l, i + 1, n, a, b => by
    have a : (Bool.rec false (every f (l.take i)) (f x) : Bool) = true := a
    rw [show i + 1 + n = i + n + 1 by omega]
    show (Bool.rec false (every f (l.take (i + n))) (f x) : Bool) = true
    cases e : f x with
    | false => rw [e] at a; cases a
    | true => rw [e] at a; exact every_take a b

theorem every_all {β : Type} {f : β → Bool} {l : List β} {n : Nat} (h : l.length ≤ n) (a : every f (l.take n) = true) :
    every f l = true := List.take_of_length_le h ▸ a

theorem faces_length (a : Nat) : (faces a).length = 87 := by
  unfold faces cut
  rw [List.length_map, List.length_map]
  decide +kernel

theorem joined_tried {t a : Nat} {as : List Nat} {ls : List Ready} {n : Nat} (h : 87 ≤ n)
    (e : every (fun x => tried t as (still x ls) [x]) ((faces a).take n) = true) : tried t (a :: as) ls [] = true :=
  every_all (l := faces a) (faces_length a ▸ h) e

/-! Each choice of faces that agree is refuted, if field `t` has no face, or with all seven for `t` of 7. -/

theorem tried_0 : tried 0 [1, 6, 3, 5, 4, 2] (lessons.map ready) [] = true := joined_tried (by decide) <|
  every_take (every_take (every_take (every_take (every_take (every_take (every_take (every_take (every_take (i := 0) rfl tried_0_0) tried_0_10) tried_0_20) tried_0_30) tried_0_40) tried_0_50) tried_0_60) tried_0_70) tried_0_80

theorem tried_1 : tried 1 [0, 6, 3, 5, 2, 4] (lessons.map ready) [] = true := joined_tried (by decide) <|
  every_take (every_take (every_take (every_take (i := 0) rfl tried_1_0) tried_1_22) tried_1_44) tried_1_66

theorem tried_2 : tried 2 [0, 6, 3, 1, 4, 5] (lessons.map ready) [] = true := joined_tried (by decide) <|
  every_take (every_take (every_take (every_take (every_take (i := 0) rfl tried_2_0) tried_2_18) tried_2_36) tried_2_54) tried_2_72

theorem tried_3 : tried 3 [0, 6, 1, 2, 4, 5] (lessons.map ready) [] = true := joined_tried (by decide) <|
  every_take (every_take (every_take (every_take (every_take (every_take (i := 0) rfl tried_3_0) tried_3_15) tried_3_30) tried_3_45) tried_3_60) tried_3_75

theorem tried_7 : tried 7 [0, 6, 3, 1, 4, 2, 5] (lessons.map ready) [] = true := joined_tried (by decide) <|
  every_take (every_take (every_take (every_take (every_take (every_take (i := 0) rfl tried_7_0) tried_7_15) tried_7_30) tried_7_45) tried_7_60) tried_7_75

theorem all_ended : ∀ l ∈ lessons, ended l = true := by
  have h := every_take (i := 0) (f := ended) (l := lessons) rfl ends_0
  replace h := every_take h ends_8
  replace h := every_take h ends_16
  replace h := every_take h ends_24
  replace h := every_take h ends_32
  replace h := every_take h ends_40
  replace h := every_take h ends_48
  replace h := every_take h ends_51
  replace h := every_take h ends_53
  replace h := every_take h ends_55
  replace h := every_take h ends_57
  replace h := every_take h ends_59
  replace h := every_take h ends_60
  replace h := every_take h ends_61
  replace h := every_take h ends_62
  replace h := every_take h ends_63
  replace h := every_take h ends_64
  replace h := every_take h ends_65
  replace h := every_take h ends_66
  replace h := every_take h ends_67
  replace h := every_take h ends_68
  replace h := every_take h ends_69
  replace h := every_take h ends_70
  replace h := every_take h ends_71
  replace h := every_take h ends_73
  replace h := every_take h ends_75
  replace h := every_take h ends_76
  replace h := every_take h ends_77
  replace h := every_take h ends_78
  replace h := every_take h ends_80
  replace h := every_take h ends_82
  replace h := every_take h ends_83
  replace h := every_take h ends_84
  replace h := every_take h ends_85
  replace h := every_take h ends_86
  replace h := every_take h ends_87
  replace h := every_take h ends_95
  replace h := every_take h ends_100
  replace h := every_take h ends_103
  replace h := every_take h ends_104
  replace h := every_take h ends_105
  replace h := every_take h ends_106
  replace h := every_take h ends_107
  replace h := every_take h ends_108
  replace h := every_take h ends_109
  replace h := every_take h ends_110
  replace h := every_take h ends_115
  replace h := every_take h ends_123
  replace h := every_take h ends_128
  replace h := every_take h ends_132
  replace h := every_take h ends_135
  replace h := every_take h ends_138
  replace h := every_take h ends_140
  replace h := every_take h ends_142
  replace h := every_take h ends_144
  replace h := every_take h ends_146
  replace h := every_take h ends_148
  replace h := every_take h ends_149
  replace h := every_take h ends_150
  replace h := every_take h ends_151
  replace h := every_take h ends_152
  replace h := every_take h ends_153
  exact of_every (every_all (by decide +kernel) h)

end Cleap.Tests.REP186
