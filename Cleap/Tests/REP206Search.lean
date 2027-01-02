import Cleap.Tests.REP206Part5
import Cleap.Tests.REP206Part6
import Cleap.Bridge.REP191Pair

/-!
# Cleap.Tests.REP206Search: what the certificates say (step REP206)

doc/trace/REP206.md. **`all_told`**: all lessons hold. **`searched_none`**: 60 of them have no words, so there is no table without `0, 1, 2, 3`
and one of their lists.
-/

namespace Cleap.Tests.REP206

open REP194 (lessonAt allMatch nth numbers unpack)
open REP205 (course more sets_right)

open Cleap.Trace.Obs.FieldsEnv Two
open Absent (Word)
open REP150 (S₆)
open REP194 (wordOf)

set_option Elab.async false
set_option maxRecDepth 100000

/-- **All lessons hold.** -/
theorem all_told : ∀ i < 13291, (course data sets).Told i :=
  more sets_ done71 <| more sets_ done70 <|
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
  (10053, [0, 1, 2, 3, 4]), (10060, [0, 1, 2, 4, 3]), (10240, [0, 1, 3, 2, 4]), (10317, [0, 1, 3, 4, 2]), (10322, [0, 1, 4, 2, 3]),
  (10383, [0, 2, 1, 3, 4]), (10457, [0, 2, 1, 4, 3]), (10514, [0, 2, 3, 1, 4]), (10548, [0, 2, 4, 1, 3]), (10587, [0, 2, 4, 3, 1]),
  (10651, [0, 3, 1, 2, 4]), (10689, [0, 3, 1, 4, 2]), (10734, [0, 3, 2, 1, 4]), (10779, [0, 3, 2, 4, 1]), (10816, [0, 3, 4, 1, 2]),
  (10891, [0, 3, 4, 2, 1]), (10978, [0, 4, 1, 3, 2]), (11059, [0, 4, 2, 3, 1]), (11092, [0, 4, 3, 1, 2]), (11280, [1, 0, 2, 3, 4]),
  (11326, [1, 0, 3, 2, 4]), (11382, [1, 0, 3, 4, 2]), (11425, [1, 0, 4, 3, 2]), (11447, [1, 2, 0, 3, 4]), (11556, [1, 2, 3, 4, 0]),
  (11618, [1, 2, 4, 3, 0]), (11710, [1, 3, 0, 2, 4]), (11752, [1, 3, 0, 4, 2]), (11814, [1, 3, 2, 0, 4]), (11873, [1, 3, 2, 4, 0]),
  (11928, [1, 3, 4, 0, 2]), (11986, [1, 3, 4, 2, 0]), (12073, [1, 4, 2, 3, 0]), (12132, [1, 4, 3, 2, 0]), (12160, [2, 0, 1, 3, 4]),
  (12214, [2, 0, 3, 1, 4]), (12263, [2, 0, 3, 4, 1]), (12312, [2, 0, 4, 3, 1]), (12386, [2, 1, 0, 3, 4]), (12441, [2, 1, 3, 0, 4]),
  (12483, [2, 1, 3, 4, 0]), (12510, [2, 1, 4, 3, 0]), (12546, [2, 3, 0, 1, 4]), (12584, [2, 3, 0, 4, 1]), (12609, [2, 3, 1, 0, 4]),
  (12661, [2, 3, 1, 4, 0]), (12702, [2, 3, 4, 0, 1]), (12727, [2, 3, 4, 1, 0]), (12765, [2, 4, 1, 3, 0]), (12798, [2, 4, 3, 1, 0]),
  (12922, [3, 0, 1, 2, 4]), (12941, [3, 0, 2, 1, 4]), (12982, [3, 1, 0, 2, 4]), (13013, [3, 1, 2, 0, 4]), (13047, [3, 1, 2, 4, 0]),
  (13109, [3, 1, 4, 2, 0]), (13133, [3, 2, 0, 1, 4]), (13187, [3, 2, 1, 0, 4]), (13244, [3, 2, 1, 4, 0]), (13290, [3, 2, 4, 1, 0])]

/-- The lists alone. -/
def searched : List Word := roots.map (·.2)

theorem roots_right : (roots.all fun r => Nat.blt r.1 13291 && ((course data sets).words r.1).isEmpty &&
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

end Cleap.Tests.REP206
