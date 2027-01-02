import Cleap.Tests.REP203Search0
import Cleap.Tests.REP203Search1
import Cleap.Tests.REP203Search2
import Cleap.Tests.REP203Search3
import Cleap.Tests.REP203Search4
import Cleap.Tests.REP203Search5
import Cleap.Tests.REP203Search6
import Cleap.Tests.REP203Search7
import Cleap.Tests.REP203Search8

/-!
# Cleap.Tests.REP203Kinds: the refuted choices of three absent lists (step REP203)

doc/trace/REP203.md; results in doc/reports/REPORT-REP203.md. `scripts/rep203/write.py` wrote this module. It gathers the
certificates for each shape of the three lists: `kindsA` are the second and third lists for the first shape, and so on.
-/

namespace Cleap.Tests.REP203

open Cleap.Trace.Obs.FieldsEnv
open Absent (Word)

/-! ## A: the shape 3, 3, 3, 3, 2, 2, 2 -/

def kindsA : List (Word × Word) := part3_5.map lists

theorem refutedA : ∀ k ∈ kindsA, Three.Refuted 3 k.1 k.2 := right3_5

/-! ## B: the shape 4, 3, 3, 2, 2, 3, 2 -/

def kindsB3 : List (Word × Word) := part6_5.map lists

theorem refutedB3 : ∀ k ∈ kindsB3, Three.Refuted 4 k.1 k.2 := right6_5

def kindsB2 : List (Word × Word) := part5_5.map lists ++ kindsB3

theorem refutedB2 : ∀ k ∈ kindsB2, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right5_5 k) (refutedB3 k)

def kindsB1 : List (Word × Word) := part2_5.map lists ++ kindsB2

theorem refutedB1 : ∀ k ∈ kindsB1, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right2_5 k) (refutedB2 k)

def kindsB : List (Word × Word) := part0_4.map lists ++ kindsB1

theorem refutedB : ∀ k ∈ kindsB, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right0_4 k) (refutedB1 k)

/-! ## C: the shape 4, 3, 3, 3, 3, 2, 2 -/

def kindsC6 : List (Word × Word) := part8_0.map lists

theorem refutedC6 : ∀ k ∈ kindsC6, Three.Refuted 4 k.1 k.2 := right8_0

def kindsC5 : List (Word × Word) := part6_0.map lists ++ kindsC6

theorem refutedC5 : ∀ k ∈ kindsC5, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right6_0 k) (refutedC6 k)

def kindsC4 : List (Word × Word) := part4_5.map lists ++ kindsC5

theorem refutedC4 : ∀ k ∈ kindsC4, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right4_5 k) (refutedC5 k)

def kindsC3 : List (Word × Word) := part3_2.map lists ++ kindsC4

theorem refutedC3 : ∀ k ∈ kindsC3, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right3_2 k) (refutedC4 k)

def kindsC2 : List (Word × Word) := [([2, 0, 1], [3, 0, 1])] ++ kindsC3

theorem refutedC2 : ∀ k ∈ kindsC2, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right1_0 k) (refutedC3 k)

def kindsC1 : List (Word × Word) := part0_2.map lists ++ kindsC2

theorem refutedC1 : ∀ k ∈ kindsC1, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right0_2 k) (refutedC2 k)

def kindsC : List (Word × Word) := [([1, 0, 2], [1, 0, 3])] ++ kindsC1

theorem refutedC : ∀ k ∈ kindsC, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right0_0 k) (refutedC1 k)

/-! ## D: the shape 4, 4, 3, 4, 2, 2, 2 -/

def kindsD9 : List (Word × Word) := part8_1.map lists

theorem refutedD9 : ∀ k ∈ kindsD9, Three.Refuted 4 k.1 k.2 := right8_1

def kindsD8 : List (Word × Word) := part7_5.map lists ++ kindsD9

theorem refutedD8 : ∀ k ∈ kindsD8, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right7_5 k) (refutedD9 k)

def kindsD7 : List (Word × Word) := part6_3.map lists ++ kindsD8

theorem refutedD7 : ∀ k ∈ kindsD7, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right6_3 k) (refutedD8 k)

def kindsD6 : List (Word × Word) := part6_1.map lists ++ kindsD7

theorem refutedD6 : ∀ k ∈ kindsD6, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right6_1 k) (refutedD7 k)

def kindsD5 : List (Word × Word) := part5_0.map lists ++ kindsD6

theorem refutedD5 : ∀ k ∈ kindsD5, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right5_0 k) (refutedD6 k)

def kindsD4 : List (Word × Word) := part4_3.map lists ++ kindsD5

theorem refutedD4 : ∀ k ∈ kindsD4, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right4_3 k) (refutedD5 k)

def kindsD3 : List (Word × Word) := part3_3.map lists ++ kindsD4

theorem refutedD3 : ∀ k ∈ kindsD3, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right3_3 k) (refutedD4 k)

def kindsD2 : List (Word × Word) := part3_1.map lists ++ kindsD3

theorem refutedD2 : ∀ k ∈ kindsD2, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right3_1 k) (refutedD3 k)

def kindsD1 : List (Word × Word) := [([1, 0, 3, 2], [0, 4, 1])] ++ kindsD2

theorem refutedD1 : ∀ k ∈ kindsD1, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right2_0 k) (refutedD2 k)

def kindsD : List (Word × Word) := part0_1.map lists ++ kindsD1

theorem refutedD : ∀ k ∈ kindsD, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right0_1 k) (refutedD1 k)

/-! ## E: the shape 4, 4, 4, 3, 3, 3, 2 -/

def kindsE29 : List (Word × Word) := part8_5.map lists

theorem refutedE29 : ∀ k ∈ kindsE29, Three.Refuted 4 k.1 k.2 := right8_5

def kindsE28 : List (Word × Word) := part8_4.map lists ++ kindsE29

theorem refutedE28 : ∀ k ∈ kindsE28, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right8_4 k) (refutedE29 k)

def kindsE27 : List (Word × Word) := part8_3.map lists ++ kindsE28

theorem refutedE27 : ∀ k ∈ kindsE27, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right8_3 k) (refutedE28 k)

def kindsE26 : List (Word × Word) := part8_2.map lists ++ kindsE27

theorem refutedE26 : ∀ k ∈ kindsE26, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right8_2 k) (refutedE27 k)

def kindsE25 : List (Word × Word) := part7_4.map lists ++ kindsE26

theorem refutedE25 : ∀ k ∈ kindsE25, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right7_4 k) (refutedE26 k)

def kindsE24 : List (Word × Word) := part7_3.map lists ++ kindsE25

theorem refutedE24 : ∀ k ∈ kindsE24, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right7_3 k) (refutedE25 k)

def kindsE23 : List (Word × Word) := part7_2.map lists ++ kindsE24

theorem refutedE23 : ∀ k ∈ kindsE23, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right7_2 k) (refutedE24 k)

def kindsE22 : List (Word × Word) := part7_1.map lists ++ kindsE23

theorem refutedE22 : ∀ k ∈ kindsE22, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right7_1 k) (refutedE23 k)

def kindsE21 : List (Word × Word) := part7_0.map lists ++ kindsE22

theorem refutedE21 : ∀ k ∈ kindsE21, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right7_0 k) (refutedE22 k)

def kindsE20 : List (Word × Word) := part6_4.map lists ++ kindsE21

theorem refutedE20 : ∀ k ∈ kindsE20, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right6_4 k) (refutedE21 k)

def kindsE19 : List (Word × Word) := part6_2.map lists ++ kindsE20

theorem refutedE19 : ∀ k ∈ kindsE19, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right6_2 k) (refutedE20 k)

def kindsE18 : List (Word × Word) := part5_4.map lists ++ kindsE19

theorem refutedE18 : ∀ k ∈ kindsE18, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right5_4 k) (refutedE19 k)

def kindsE17 : List (Word × Word) := part5_3.map lists ++ kindsE18

theorem refutedE17 : ∀ k ∈ kindsE17, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right5_3 k) (refutedE18 k)

def kindsE16 : List (Word × Word) := part5_2.map lists ++ kindsE17

theorem refutedE16 : ∀ k ∈ kindsE16, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right5_2 k) (refutedE17 k)

def kindsE15 : List (Word × Word) := part5_1.map lists ++ kindsE16

theorem refutedE15 : ∀ k ∈ kindsE15, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right5_1 k) (refutedE16 k)

def kindsE14 : List (Word × Word) := part4_4.map lists ++ kindsE15

theorem refutedE14 : ∀ k ∈ kindsE14, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right4_4 k) (refutedE15 k)

def kindsE13 : List (Word × Word) := part4_2.map lists ++ kindsE14

theorem refutedE13 : ∀ k ∈ kindsE13, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right4_2 k) (refutedE14 k)

def kindsE12 : List (Word × Word) := part4_1.map lists ++ kindsE13

theorem refutedE12 : ∀ k ∈ kindsE12, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right4_1 k) (refutedE13 k)

def kindsE11 : List (Word × Word) := part4_0.map lists ++ kindsE12

theorem refutedE11 : ∀ k ∈ kindsE11, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right4_0 k) (refutedE12 k)

def kindsE10 : List (Word × Word) := part3_4.map lists ++ kindsE11

theorem refutedE10 : ∀ k ∈ kindsE10, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right3_4 k) (refutedE11 k)

def kindsE9 : List (Word × Word) := part3_0.map lists ++ kindsE10

theorem refutedE9 : ∀ k ∈ kindsE9, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right3_0 k) (refutedE10 k)

def kindsE8 : List (Word × Word) := part2_4.map lists ++ kindsE9

theorem refutedE8 : ∀ k ∈ kindsE8, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right2_4 k) (refutedE9 k)

def kindsE7 : List (Word × Word) := part2_3.map lists ++ kindsE8

theorem refutedE7 : ∀ k ∈ kindsE7, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right2_3 k) (refutedE8 k)

def kindsE6 : List (Word × Word) := part2_2.map lists ++ kindsE7

theorem refutedE6 : ∀ k ∈ kindsE6, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right2_2 k) (refutedE7 k)

def kindsE5 : List (Word × Word) := part2_1.map lists ++ kindsE6

theorem refutedE5 : ∀ k ∈ kindsE5, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right2_1 k) (refutedE6 k)

def kindsE4 : List (Word × Word) := part1_4.map lists ++ kindsE5

theorem refutedE4 : ∀ k ∈ kindsE4, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right1_4 k) (refutedE5 k)

def kindsE3 : List (Word × Word) := part1_3.map lists ++ kindsE4

theorem refutedE3 : ∀ k ∈ kindsE3, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right1_3 k) (refutedE4 k)

def kindsE2 : List (Word × Word) := part1_2.map lists ++ kindsE3

theorem refutedE2 : ∀ k ∈ kindsE2, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right1_2 k) (refutedE3 k)

def kindsE1 : List (Word × Word) := part1_1.map lists ++ kindsE2

theorem refutedE1 : ∀ k ∈ kindsE1, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right1_1 k) (refutedE2 k)

def kindsE : List (Word × Word) := part0_3.map lists ++ kindsE1

theorem refutedE : ∀ k ∈ kindsE, Three.Refuted 4 k.1 k.2 := fun k h =>
  (List.mem_append.mp h).elim (right0_3 k) (refutedE1 k)

end Cleap.Tests.REP203
