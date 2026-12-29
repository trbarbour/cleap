import Cleap.Bridge.REP161Parts
import Cleap.Tests.REP160Data

/-!
# Cleap.Tests.REP161Data: the long signatures, and what their certificates say (step REP161)

doc/TASK-LEAN-AFTER-1379.md; results in doc/reports/REPORT-REP161.md. Six fields, `0` to `5`. The extra words of a table are the empty one
and the absent word `0, 1, 2, 3, 4`. The signatures are those of step REP160.

* **`codes`**: the 106 signatures of the review's note, in its order. `Excluded c`: no table has the words of `c`.
* `all`: whether some certificates exclude their signatures. **`excluded_all`**: then they do.
* `begins`, `goes`: the first and the other parts of a long certificate. **`excluded_begins`**, `void_goes`: what they show together.
-/

namespace Cleap.Tests.REP161

open Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Open Reuse
open Absent (Word)
open REP72Example (S₆ good₆)
open REP160 (arranged signed letters check excluded)

/-- The absent word. -/
def five : List Word := [[0, 1, 2, 3, 4]]

/-- The signatures, a digit for each three fields, with a digit 1 in front. -/
def packed : List Nat := [
  0x111150000001121343555, 0x110113453552114313555, 0x113113053053113513254, 0x111010454551213144555,
  0x123452254502254512543, 0x123452424502424514253, 0x100050020552211552345, 0x111150454501151544523,
  0x111153453051151353254, 0x113113453053113513254, 0x110113053552114313555, 0x111100454541121354544,
  0x111100020341151552555, 0x111050454541253514544, 0x123452204542214542354, 0x111150000001121344555,
  0x111100020341151553555, 0x111102220551151342225, 0x111413454501414154523, 0x120002250002213552345,
  0x123450223551223554325, 0x123452203352213352543, 0x123450253351253354253, 0x111152200551121552345,
  0x121112204552251112345, 0x101002004303153553555, 0x120012200342253552555, 0x121452424502424514253,
  0x121102254552211342555, 0x103453453503453513524, 0x100100203042454554555, 0x113103453553123143555,
  0x100050050353453153254, 0x113103253553123143555, 0x123053203553213553245, 0x123050223551223554325,
  0x100050050353253153254, 0x100010020543453353353, 0x100100203041454554555, 0x100010020543253353353,
  0x111150000001121342555, 0x101002004303253553555, 0x123452054542154543524, 0x111013454551213144555,
  0x111403454551424314555, 0x111012454551213144555, 0x110003420002253552555, 0x110113253552114313555,
  0x103003003503153153254, 0x120452204542214542354, 0x123050253351253354253, 0x120012200342254552555,
  0x123452253052253152354, 0x103013023043153553555, 0x121452404552414554325, 0x121112203552251112345,
  0x100010020352454544544, 0x111102454541121354544, 0x103013023043253553555, 0x123452024552124553245,
  0x111103253351121543353, 0x100150253501454544544, 0x101112253553421112555, 0x100010050551121343555,
  0x123453454303454314325, 0x120452024552124553245, 0x100010020353454544544, 0x113453450543451542543,
  0x121102253552211342555, 0x111010454541213154544, 0x100050050542454514523, 0x111102224551151342225,
  0x111152203551121552345, 0x123150223551223554325, 0x100050020552214552345, 0x100400404053454514523,
  0x100010050551121344555, 0x110003420002254552555, 0x121452024552124553245, 0x111102223551151342225,
  0x113453450353451352354, 0x123453454053454154253, 0x100050050541454514523, 0x100050020341111114555,
  0x110113053352114513353, 0x123453450543451542543, 0x100100203052454544544, 0x100010050342224552225,
  0x100050020341111113555, 0x103453450543451542543, 0x100410424301454554555, 0x123453450353451352354,
  0x123400050551111114555, 0x123450223351223354523, 0x123050223351223354523, 0x123452024542124543254,
  0x110003450002223552225, 0x120452024542124543254, 0x100100203051454544544, 0x113453450343451342345,
  0x101002004503153353353, 0x123150223351223354523, 0x123450000001111112555, 0x101002004503253353353,
  0x103453450343451342345, 0x110113253352114513353]

/-- **The signatures.** -/
def codes : List (List Nat) := packed.map fun n => read 4 [n]

/-- **No table has the words of this signature.** -/
def Excluded (c : List Nat) : Prop := ∀ F : List Nat → Prop, Bij.Exact [0, 1, 2, 3, 4] (List.range 6) F → ¬ ∀ w ∈ arranged c, F w

theorem five_apart : Exactly.Apart five (List.range 6) := by decide

theorem five_words : ∀ g ∈ five, g.Nodup ∧ ∀ x ∈ g, x ∈ List.range 6 := by decide

/-- Whether each certificate excludes its signature. -/
noncomputable def all (l : List (Nat × List Nat)) : Bool := l.all fun x => check five (read 4 [x.1]) (read 12 x.2)

/-- The signatures of some certificates. -/
def names (l : List (Nat × List Nat)) : List (List Nat) := l.map fun x => read 4 [x.1]

theorem excluded_all {l : List (Nat × List Nat)} (h : all l = true) : ∀ c ∈ names l, Excluded c := fun c hc F hF => by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  exact excluded (List.all_eq_true.mp h x hx) (Exactly.counts_exact hF) hF.lone.none five_apart five_words

/-! ## Long certificates -/

/-- No state of the list is true of a table. -/
def Void (st : Stack) : Prop := ∀ F, Bij.Exact [0, 1, 2, 3, 4] (List.range 6) F → ¬ Stack.Has (Exactly.Fits S₆ F) st

/-- The first part of a certificate. -/
noncomputable def begins (code : List Nat) (goal : Stack) (steps : List Nat) : Bool :=
  signed code && Exactly.starts S₆ 11 five (letters ++ arranged code) goal steps

/-- Another part, from one list of states to the next one. -/
noncomputable def goes (st goal : Stack) (steps : List Nat) : Bool := Exactly.leads (rows S₆ 11) goal steps st

theorem void_nil : Void .nil := fun _ _ h => h

theorem void_goes {st goal : Stack} {steps : List Nat} (hn : Void goal) (h : goes st goal steps = true) : Void st := fun F hF =>
  Exactly.leads_sound good₆ (Exactly.counts_exact hF) (by decide) five_apart (hn F hF) h

theorem excluded_begins {code steps : List Nat} {goal : Stack} (hn : Void goal) (h : begins code goal steps = true) :
    Excluded code := fun F hF hw =>
  have S := Exactly.counts_exact hF
  Exactly.starts_sound good₆ S (by decide) five_apart (Bool.and_eq_true_iff.mp h).2 five_words (hn F hF) fun w h => by
    rcases List.mem_append.mp h with h | h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact S.letter hF.lone.none hx
    · exact hw w h

end Cleap.Tests.REP161
