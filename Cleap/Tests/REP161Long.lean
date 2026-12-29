import Cleap.Tests.REP161Cert4

/-!
# Cleap.Tests.REP161Long: six fields without `0, 1, 2, 3, 4` (step REP161)

doc/TASK-LEAN-AFTER-1379.md; results in doc/reports/REPORT-REP161.md.

* **`long`**: let the extra words of a table be the empty one and the absent word `0, 1, 2, 3, 4`. Then it doesn't have all words of any
  of the 106 signatures. `long_tails`: the same for a list of tails with the empty one.
* Controls. `mismatched`: a certificate is refused for another signature, or for another absent word. `cut_short`: so is one without its
  last step. `wrong_end`: a part of a long certificate is refused if it doesn't end at the states that the next part begins with.
-/

namespace Cleap.Tests.REP161

open Cleap.Trace.Obs.FieldsEnv Cleap.Trace.Obs.FieldsEnv.Open Reuse
open REP160 (arranged signed check)

set_option Elab.async false
set_option maxRecDepth 100000

/-- The signatures of all certificates. -/
def finished : List (List Nat) :=
  names certs1 ++ names certs2 ++ names certs3 ++ names certs4 ++ names certs5 ++ names certs6 ++ names certs7 ++ names certs8 ++
    names certs9 ++ [read 4 [0x123150223351223354523], read 4 [0x103453450343451342345], read 4 [0x110113253352114513353]]

theorem finished_excluded : ∀ c ∈ finished, Excluded c := by
  unfold finished
  have both {l l' : List (List Nat)} (h : ∀ c ∈ l, Excluded c) (h' : ∀ c ∈ l', Excluded c) : ∀ c ∈ l ++ l', Excluded c :=
    fun c hc => (List.mem_append.mp hc).elim (h c) (h' c)
  exact both (both (both (both (both (both (both (both (both part1 part2) part3) part4) part5) part6) part7) part8) part9)
    (both long1 (both long2 long3))

theorem codes_finished : (codes.all fun c => finished.any fun d => Absent.same c d) = true := by decide +kernel

/-- **No table for six fields with exactly one word more, `0, 1, 2, 3, 4`, and without this word has the words of one of the
signatures.** -/
theorem long : ∀ c ∈ codes, ∀ F : List Nat → Prop, Bij.Exact [0, 1, 2, 3, 4] (List.range 6) F → ¬ ∀ w ∈ arranged c, F w := fun c hc => by
  obtain ⟨d, hd, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp codes_finished c hc)
  exact Absent.same_iff.mp e ▸ finished_excluded d hd

/-- **The same for a list of tails** whose extra ones are the empty one and the absent one. -/
theorem long_tails {ws : List (List Nat)} (S : Rest.Surplus ws (List.range 6) [[0, 1, 2, 3, 4], []]) (hd : ws.Nodup)
    (a : [0, 1, 2, 3, 4] ∉ ws) : ∀ c ∈ codes, ¬ ∀ w ∈ arranged c, w ∈ ws := fun c hc hw =>
  long c hc _ (Bij.exact_of S (nodup_range 6) (by decide) hd (by decide) a) fun w h =>
    Exactly.still_there (hw w h) fun e => empty_not c hc (e ▸ h)
where
  /-- The empty word has no place in a signature. -/
  empty_not : ∀ c ∈ codes, [] ∉ arranged c := by decide +kernel

/-! ## Controls -/

/-- A short certificate, the first one. -/
def one : List Nat := (certs1.head?.map (read 12 ·.2)).getD []

/-- **A certificate is refused for another signature, for another absent word, and for a list that isn't a signature.** -/
theorem mismatched : check five (codes.getD 0 []) one = true ∧ check five (codes.getD 1 []) one = false ∧
    check [[0, 1, 2, 3, 5]] (codes.getD 0 []) one = false ∧ check five ((codes.getD 0 []).set 0 3) one = false := by decide +kernel

/-- **So is one without its last step**, for each signature of the first list. -/
theorem cut_short : (certs1.any fun x => check five (read 4 [x.1]) (read 12 x.2).dropLast) = false := by decide +kernel

/-- **A part must end where the next one begins.** -/
theorem wrong_end : goes long3Goal1 .nil long3Steps2.dropLast = false ∧
    begins (read 4 [0x110113253352114513353]) .nil long3Steps1 = false := by decide +kernel

/-- How many signatures there are, all of them different. -/
theorem counts : codes.length = 106 ∧ codes.Nodup ∧ finished.length = 106 ∧ (codes.all signed) = true := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.same_eq' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.same_eq
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.leads_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.leads_sound
/-- info: 'Cleap.Trace.Obs.FieldsEnv.Open.Exactly.starts_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Trace.Obs.FieldsEnv.Open.Exactly.starts_sound
/-- info: 'Cleap.Tests.REP161.five_apart' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.five_apart
/-- info: 'Cleap.Tests.REP161.five_words' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.five_words
/-- info: 'Cleap.Tests.REP161.excluded_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.excluded_all
/-- info: 'Cleap.Tests.REP161.void_nil' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.void_nil
/-- info: 'Cleap.Tests.REP161.void_goes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.void_goes
/-- info: 'Cleap.Tests.REP161.excluded_begins' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.excluded_begins
/-- info: 'Cleap.Tests.REP161.long3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.long3
/-- info: 'Cleap.Tests.REP161.done2' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.done2
/-- info: 'Cleap.Tests.REP161.part2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.part2
/-- info: 'Cleap.Tests.REP161.long2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.long2
/-- info: 'Cleap.Tests.REP161.long1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.long1
/-- info: 'Cleap.Tests.REP161.done8' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.done8
/-- info: 'Cleap.Tests.REP161.part8' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.part8
/-- info: 'Cleap.Tests.REP161.done1' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.done1
/-- info: 'Cleap.Tests.REP161.part1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.part1
/-- info: 'Cleap.Tests.REP161.done6' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.done6
/-- info: 'Cleap.Tests.REP161.part6' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.part6
/-- info: 'Cleap.Tests.REP161.done4' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.done4
/-- info: 'Cleap.Tests.REP161.part4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.part4
/-- info: 'Cleap.Tests.REP161.done3' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.done3
/-- info: 'Cleap.Tests.REP161.part3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.part3
/-- info: 'Cleap.Tests.REP161.done7' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.done7
/-- info: 'Cleap.Tests.REP161.part7' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.part7
/-- info: 'Cleap.Tests.REP161.done9' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.done9
/-- info: 'Cleap.Tests.REP161.part9' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.part9
/-- info: 'Cleap.Tests.REP161.done5' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.done5
/-- info: 'Cleap.Tests.REP161.part5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.part5
/-- info: 'Cleap.Tests.REP161.finished_excluded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.finished_excluded
/-- info: 'Cleap.Tests.REP161.codes_finished' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.codes_finished
/-- info: 'Cleap.Tests.REP161.long' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.long
/-- info: 'Cleap.Tests.REP161.long_tails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.long_tails
/-- info: 'Cleap.Tests.REP161.mismatched' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.mismatched
/-- info: 'Cleap.Tests.REP161.cut_short' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.cut_short
/-- info: 'Cleap.Tests.REP161.wrong_end' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.wrong_end
/-- info: 'Cleap.Tests.REP161.counts' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms Cleap.Tests.REP161.counts

end Cleap.Tests.REP161
