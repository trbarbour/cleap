import Cleap.Tests.REP217Search8
import Cleap.Tests.REP217Search9
import Cleap.Tests.REP217End0
import Cleap.Tests.REP217End1

/-!
# Cleap.Tests.REP217Kinds: all certificates of step REP217 together

doc/trace/REP217.md; results in doc/reports/REPORT-REP217.md. `scripts/rep217/write.py` wrote this module.
-/

namespace Cleap.Tests.REP217

open Cleap.Trace.Obs.FieldsEnv
open Absent (Word)
open REP203 (lists)

/-- **The refuted choices**: the lists `r` and `q`. -/
def kinds : List (Word × Word) := [
  part0_0.map lists,
  part0_1.map lists,
  part0_2.map lists,
  part0_3.map lists,
  part0_4.map lists,
  part0_5.map lists,
  part0_6.map lists,
  part1_0.map lists,
  part1_1.map lists,
  part1_2.map lists,
  part1_3.map lists,
  part1_4.map lists,
  part1_5.map lists,
  part2_0.map lists,
  part2_1.map lists,
  part2_2.map lists,
  part2_3.map lists,
  part2_4.map lists,
  part2_5.map lists,
  part2_6.map lists,
  part3_0.map lists,
  part3_1.map lists,
  part3_2.map lists,
  part3_3.map lists,
  part3_4.map lists,
  part3_5.map lists,
  part3_6.map lists,
  part4_0.map lists,
  part4_1.map lists,
  part4_2.map lists,
  part4_3.map lists,
  part4_4.map lists,
  part4_5.map lists,
  part4_6.map lists,
  part5_0.map lists,
  part5_1.map lists,
  part5_2.map lists,
  part5_3.map lists,
  part5_4.map lists,
  part5_5.map lists,
  part5_6.map lists,
  part6_0.map lists,
  part6_1.map lists,
  part6_2.map lists,
  part6_3.map lists,
  part6_4.map lists,
  part6_5.map lists,
  part6_6.map lists,
  part7_0.map lists,
  part7_1.map lists,
  part7_2.map lists,
  part7_3.map lists,
  part7_4.map lists,
  part7_5.map lists,
  part8_0.map lists,
  part8_1.map lists,
  part8_2.map lists,
  part8_3.map lists,
  part8_4.map lists,
  part8_5.map lists,
  part8_6.map lists,
  part9_0.map lists,
  part9_1.map lists,
  part9_2.map lists,
  part9_3.map lists,
  part9_4.map lists,
  part9_5.map lists].flatten

theorem refuted : ∀ k ∈ kinds, Three.Refuted 3 k.1 k.2 := fun k h =>
  have ⟨l, hl, hk⟩ := List.mem_flatten.mp h
  have all : ∀ l ∈ [part0_0.map lists, part0_1.map lists, part0_2.map lists, part0_3.map lists, part0_4.map lists, part0_5.map lists, part0_6.map lists, part1_0.map lists, part1_1.map lists, part1_2.map lists, part1_3.map lists, part1_4.map lists, part1_5.map lists, part2_0.map lists, part2_1.map lists, part2_2.map lists, part2_3.map lists, part2_4.map lists, part2_5.map lists, part2_6.map lists, part3_0.map lists, part3_1.map lists, part3_2.map lists, part3_3.map lists, part3_4.map lists, part3_5.map lists, part3_6.map lists, part4_0.map lists, part4_1.map lists, part4_2.map lists, part4_3.map lists, part4_4.map lists, part4_5.map lists, part4_6.map lists, part5_0.map lists, part5_1.map lists, part5_2.map lists, part5_3.map lists, part5_4.map lists, part5_5.map lists, part5_6.map lists, part6_0.map lists, part6_1.map lists, part6_2.map lists, part6_3.map lists, part6_4.map lists, part6_5.map lists, part6_6.map lists, part7_0.map lists, part7_1.map lists, part7_2.map lists, part7_3.map lists, part7_4.map lists, part7_5.map lists, part8_0.map lists, part8_1.map lists, part8_2.map lists, part8_3.map lists, part8_4.map lists, part8_5.map lists, part8_6.map lists, part9_0.map lists, part9_1.map lists, part9_2.map lists, part9_3.map lists, part9_4.map lists, part9_5.map lists], ∀ k ∈ l, Three.Refuted 3 k.1 k.2 :=
    List.forall_mem_cons.mpr ⟨right0_0, List.forall_mem_cons.mpr ⟨right0_1, List.forall_mem_cons.mpr ⟨right0_2, List.forall_mem_cons.mpr ⟨right0_3, List.forall_mem_cons.mpr ⟨right0_4, List.forall_mem_cons.mpr ⟨right0_5, List.forall_mem_cons.mpr ⟨right0_6, List.forall_mem_cons.mpr ⟨right1_0, List.forall_mem_cons.mpr ⟨right1_1, List.forall_mem_cons.mpr ⟨right1_2, List.forall_mem_cons.mpr ⟨right1_3, List.forall_mem_cons.mpr ⟨right1_4, List.forall_mem_cons.mpr ⟨right1_5, List.forall_mem_cons.mpr ⟨right2_0, List.forall_mem_cons.mpr ⟨right2_1, List.forall_mem_cons.mpr ⟨right2_2, List.forall_mem_cons.mpr ⟨right2_3, List.forall_mem_cons.mpr ⟨right2_4, List.forall_mem_cons.mpr ⟨right2_5, List.forall_mem_cons.mpr ⟨right2_6, List.forall_mem_cons.mpr ⟨right3_0, List.forall_mem_cons.mpr ⟨right3_1, List.forall_mem_cons.mpr ⟨right3_2, List.forall_mem_cons.mpr ⟨right3_3, List.forall_mem_cons.mpr ⟨right3_4, List.forall_mem_cons.mpr ⟨right3_5, List.forall_mem_cons.mpr ⟨right3_6, List.forall_mem_cons.mpr ⟨right4_0, List.forall_mem_cons.mpr ⟨right4_1, List.forall_mem_cons.mpr ⟨right4_2, List.forall_mem_cons.mpr ⟨right4_3, List.forall_mem_cons.mpr ⟨right4_4, List.forall_mem_cons.mpr ⟨right4_5, List.forall_mem_cons.mpr ⟨right4_6, List.forall_mem_cons.mpr ⟨right5_0, List.forall_mem_cons.mpr ⟨right5_1, List.forall_mem_cons.mpr ⟨right5_2, List.forall_mem_cons.mpr ⟨right5_3, List.forall_mem_cons.mpr ⟨right5_4, List.forall_mem_cons.mpr ⟨right5_5, List.forall_mem_cons.mpr ⟨right5_6, List.forall_mem_cons.mpr ⟨right6_0, List.forall_mem_cons.mpr ⟨right6_1, List.forall_mem_cons.mpr ⟨right6_2, List.forall_mem_cons.mpr ⟨right6_3, List.forall_mem_cons.mpr ⟨right6_4, List.forall_mem_cons.mpr ⟨right6_5, List.forall_mem_cons.mpr ⟨right6_6, List.forall_mem_cons.mpr ⟨right7_0, List.forall_mem_cons.mpr ⟨right7_1, List.forall_mem_cons.mpr ⟨right7_2, List.forall_mem_cons.mpr ⟨right7_3, List.forall_mem_cons.mpr ⟨right7_4, List.forall_mem_cons.mpr ⟨right7_5, List.forall_mem_cons.mpr ⟨right8_0, List.forall_mem_cons.mpr ⟨right8_1, List.forall_mem_cons.mpr ⟨right8_2, List.forall_mem_cons.mpr ⟨right8_3, List.forall_mem_cons.mpr ⟨right8_4, List.forall_mem_cons.mpr ⟨right8_5, List.forall_mem_cons.mpr ⟨right8_6, List.forall_mem_cons.mpr ⟨right9_0, List.forall_mem_cons.mpr ⟨right9_1, List.forall_mem_cons.mpr ⟨right9_2, List.forall_mem_cons.mpr ⟨right9_3, List.forall_mem_cons.mpr ⟨right9_4, List.forall_mem_singleton.mpr right9_5⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all l hl k hk

/-- **The other choices**, with their endings. -/
def endings : List Ending := [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9]

theorem ended : ∀ e ∈ endings, e.Right := List.forall_mem_cons.mpr ⟨⟨e0clean, e0first, e0second⟩, List.forall_mem_cons.mpr ⟨⟨e1clean, e1first, e1second⟩, List.forall_mem_cons.mpr ⟨⟨e2clean, e2first, e2second⟩, List.forall_mem_cons.mpr ⟨⟨e3clean, e3first, e3second⟩, List.forall_mem_cons.mpr ⟨⟨e4clean, e4first, e4second⟩, List.forall_mem_cons.mpr ⟨⟨e5clean, e5first, e5second⟩, List.forall_mem_cons.mpr ⟨⟨e6clean, e6first, e6second⟩, List.forall_mem_cons.mpr ⟨⟨e7clean, e7first, e7second⟩, List.forall_mem_cons.mpr ⟨⟨e8clean, e8first, e8second⟩, List.forall_mem_singleton.mpr ⟨e9clean, e9first, e9second⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end Cleap.Tests.REP217
