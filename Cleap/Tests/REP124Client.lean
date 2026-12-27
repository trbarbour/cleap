import Cleap.Bridge.REP124Auto
import Cleap.Tests.REP51Nested
import Cleap.Tests.REP76Queries
import Cleap.Tests.REP107Queries
import Cleap.Tests.REP115Client
import Cleap.Tests.REP124Queries

/-!
# Cleap.Tests.REP124Client: agreement and counts for queries that draw in branches, with no proof by hand (step REP124)

doc/TASK-LEAN-AFTER-1147.md, "REP124"; `Cleap/Bridge/REP124Auto.lean`; doc/reports/REPORT-REP124.md. The queries are in
`Cleap/Tests/REP124Queries.lean` and in those of steps REP76, REP101, REP107 and REP115. This module imports them.

1. The agreement of 16 generated queries with their texts, each by `late_agreement% q`. Three are uniform in a bit from outside.
2. Their labels and typed counts. The numbers come from the texts, for every positive fuel.
3. **What is refused**: programs with the labels exchanged or used twice, a text with its branches exchanged, a world with a wrong
   type, and queries outside the fragment. For the wrong programs a theorem says that there is no proof.
-/

namespace Cleap.Tests.REP124Client

open Cleap.REP31 (bit)
open Cleap.REP35 (Raw)
open Cleap.REP51 (World bitTy)
open Cleap.REP69 (Count)
open Cleap.REP76 (at1 ofTm ways reads nodes «public»)
open Cleap.REP91 (refer)
open Cleap.REP101 (LateFollows textOf)
open Cleap.REP115
open Cleap.REP124
open Cleap.Tests.REP51Nested (outer)
open Cleap.Tests.REP101Client (trace)
open Cleap.Tests.REP115Client (oneS deepS one_follows deep_follows moved bitsAt Said said raw)
open Cleap.Tests.REP76Queries Cleap.Tests.REP101Queries Cleap.Tests.REP107Queries Cleap.Tests.REP115Queries
open Cleap.Tests.REP124Queries
open KicsLean (Program Supply NonDet unify)

/-! ## The generated proofs -/

abbrev everyS := textOf (source% every)
abbrev insideS := textOf (source% inside)
abbrev bothS := textOf (source% bothBranches)
abbrev outsideS (b : Bool) := at1 b (textOf (source% outside))
abbrev outsideAt (b : Bool) : Program Own := fun n s => outside.L n s («public» b)

/-- The two queries of step REP115, whose proofs were written by hand there. -/
theorem one_auto : LateFollows oneSide.L oneS := late_agreement% oneSide
theorem deep_auto : LateFollows deeper.L deepS := late_agreement% deeper

theorem every_follows : LateFollows every.L everyS := late_agreement% every
theorem inside_follows : LateFollows inside.L insideS := late_agreement% inside
/-- Outside the fragment of `agreement%`: a draw in each branch, and a draw below `<|>`. -/
theorem both_follows : LateFollows bothBranches.L bothS := late_agreement% bothBranches
theorem below_follows : LateFollows drawBelow.L (textOf (source% drawBelow)) := late_agreement% drawBelow
theorem outside_follows : ∀ b, LateFollows (outsideAt b) (outsideS b) := late_agreement% outside

example : LateFollows swapped.L (textOf (source% swapped)) := late_agreement% swapped
example : LateFollows demanded.L (textOf (source% demanded)) := late_agreement% demanded
example : LateFollows echo.L (textOf (source% echo)) := late_agreement% echo
example : LateFollows again.L (textOf (source% again)) := late_agreement% again
example : LateFollows twoDraws.L (textOf (source% twoDraws)) := late_agreement% twoDraws
example : LateFollows hopeless.L (textOf (source% hopeless)) := late_agreement% hopeless
example : LateFollows refused.L (textOf (source% refused)) := late_agreement% refused
example : ∀ b, LateFollows (fun n s => orInput.L n s («public» b)) (at1 b (textOf (source% orInput))) := late_agreement% orInput
example : ∀ b, LateFollows (fun n s => equalInput.L n s («public» b)) (at1 b (textOf (source% equalInput))) :=
  late_agreement% equalInput

/-! ## Labels and counts -/

/-- **Where the labels of the texts go.** In `oneSide` the unknown of one branch goes from 2 to 3. In `every` only the first label
stays. -/
theorem placements : moved oneS = [0, 1, 3, 2] ∧ moved insideS = [0, 2, 1] ∧ moved bothS = [0, 2, 1] ∧
    moved everyS = [0, 3, 2, 1, 6, 8, 7, 5, 4] ∧
    moved (outsideS true) = [0, 2, 1] := by decide +kernel

/-- **The typed worlds and the counts from runs**: exact, and the text's. -/
theorem runs : said oneSide.L oneS (bitsAt [0, 1, 3]) 0 60 = .counted true 4 2 ∧
    said inside.L insideS (bitsAt [0, 2, 1]) 0 60 = .counted true 6 2 ∧
    said bothBranches.L bothS (bitsAt [0, 2, 1]) 0 60 = .counted true 4 4 ∧
    said every.L everyS (lateWorldOf everyS) 0 255 = .counted true (ways everyS true) (ways everyS false) ∧
    [oneS, insideS, bothS, everyS].map (fun o => (ways o true, ways o false)) = [(4, 2), (6, 2), (4, 4), (44, 24)] := by
  decide +kernel

/-- **By the theorems, with the generated proof**: from the node bound on the client is exact at every positive fuel. -/
theorem every_count (n : Nat) {budget : Nat} (hb : nodes everyS ≤ budget) :
    ∃ c, countLate every.L everyS (lateWorldOf everyS) n budget = .ok c ∧ ∀ v, c.low v = if v then 44 else 24 := by
  obtain ⟨c, hc, he⟩ := countLate_enough every_follows (by decide +kernel) n hb
  exact ⟨c, hc, fun v => (countLate_exact every_follows hc he v).trans (by revert v; decide +kernel)⟩

/-- **Uniform in the bit from outside.** -/
theorem outside_count (b : Bool) (n : Nat) {budget : Nat} (hb : 7 ≤ budget) :
    ∃ c, countLate (outsideAt b) (outsideS b) (bitsAt [0, 2]) n budget = .ok c ∧
      ∀ v, c.low v = if v then (if b then 2 else 3) else (if b then 0 else 1) := by
  obtain ⟨c, hc, he⟩ := countLate_enough (outside_follows b) (by revert b; decide +kernel) n
    (Nat.le_trans (by revert b; decide +kernel) hb)
  have hW : ∀ b, lateWorldOf (outsideS b) = bitsAt [0, 2] := by decide +kernel
  have hw : ∀ b v, ways (outsideS b) v = if v then (if b then 2 else 3) else (if b then 0 else 1) := by decide +kernel
  rw [hW b] at hc
  exact ⟨c, hc, fun v => (countLate_exact (outside_follows b) hc he v).trans (hw b v)⟩

/-! ## Wrong programs -/

/-- `oneSide` with a label of one's choice for the unknown in the branch and for the equality in the other one. The generator has
3 and 2. -/
local macro "placed% " y:num e:num : term => `(fun n s =>
  let x := NonDet.hole (Supply.idAt 0 s)
  let w := NonDet.hole (Supply.idAt 1 s)
  oneSide.M1.L n
    (fun _ => KicsLean.ensure.L n (_root_.Bool.L.ofRef (unify (Supply.site $e s) _root_.Bool.L.false w)).toRef
      _root_.Bool.L.true)
    (fun _ =>
      let y := NonDet.hole (Supply.idAt $y s)
      oneSide.M2.L n (fun _ => _root_.Bool.L.false) (fun _ => _root_.Bool.L.true) y)
    x)

/-- The copy is right with the generator's labels. -/
theorem copy_right : (placed% 3 2) = oneSide.L := rfl

/-- **The labels exchanged**, as the text has them. -/
def reversed.L : Program Own := placed% 2 3
/-- **A collision**: the unknown in the branch has the label of the unknown in front. -/
def collided.L : Program Own := placed% 0 2
/-- Another collision: the unknown and the equality of the other branch have one label. -/
def shared.L : Program Own := placed% 2 2

/--
error: late_agreement%: the text has `=:=` with the label 2 here:
-/
#guard_msgs (substring := true) in
example := late_agreement% reversed for oneS
/--
error: late_agreement%: the text has an unknown with the label 3 here:
-/
#guard_msgs (substring := true) in
example := late_agreement% collided for oneS
/--
error: late_agreement%: the text has an unknown with the label 3 here:
-/
#guard_msgs (substring := true) in
example := late_agreement% shared for oneS

/-- Two programs that follow one text give the same terms. -/
theorem follows_same {p q : Program Own} {o : Option (Raw 0)} (hp : LateFollows p o) (hq : LateFollows q o) :
    refer p = refer q := by
  obtain ⟨r, rfl, hr⟩ := hp
  obtain ⟨_, h, hq⟩ := hq
  cases h
  exact funext fun n => funext fun s => (hr n s).trans (hq n s).symm

/-- **There is no proof for these three**: the names in their answers differ from the generator's. -/
theorem no_proof : ¬ LateFollows reversed.L oneS ∧ ¬ LateFollows collided.L oneS ∧ ¬ LateFollows shared.L oneS := by
  have h : trace (refer reversed.L) ≠ trace (refer oneSide.L) ∧ trace (refer collided.L) ≠ trace (refer oneSide.L) ∧
    trace (refer shared.L) ≠ trace (refer oneSide.L) := by decide +kernel
  exact ⟨fun e => h.1 (congrArg trace (follows_same e one_auto)), fun e => h.2.1 (congrArg trace (follows_same e one_auto)),
    fun e => h.2.2 (congrArg trace (follows_same e one_auto))⟩

/-- **What a wrong label does to a count** in the generator's world. The raw client calls both exact, and 4 and 2 are right. -/
theorem wrong_counts : raw (refer reversed.L) (bitsAt [0, 1, 3]) = (true, 6, 4) ∧
    raw (refer collided.L) (bitsAt [0, 1, 3]) = (true, 6, 0) := by decide +kernel

/-! ## A wrong text and a wrong type -/

/-- The text of `oneSide` with its branches exchanged. -/
def exchanged : Option (Raw 0) := some (.bind .free (.bind .free (.test (.var 1)
  (.post (.eq (.var 1) (.var 0)) (.lit true))
  (.bind .free (.test (.var 0) (.lit true) (.lit false))))))

/--
error: late_agreement%: the text has a `let` here:
-/
#guard_msgs (substring := true) in
example := late_agreement% oneSide for exchanged

/-- **A wrong type in the world is refused**, and so is a missing label. With the right world the count is made. -/
theorem wrong_type : said oneSide.L oneS [([0], bitTy), ([1], bitTy), ([3], outer)] 0 60 =
      .refused (.world (.missing [3] bitTy)) ∧
    said oneSide.L oneS (bitsAt [0, 1, 2]) 0 60 = .refused (.world (.missing [3] bitTy)) ∧
    said oneSide.L oneS (bitsAt [0, 1, 3]) 0 60 = .counted true 4 2 := by decide +kernel

/-! ## Outside the fragment -/

/--
error: late_agreement%: the result isn't a bit:
-/
#guard_msgs (substring := true) in
example := late_agreement% pairOf
/--
error: late_agreement%: the query has no text in the fragment:
-/
#guard_msgs (substring := true) in
example := late_agreement% otherType
/-- error: late_agreement%: `twoInputs` has more than one input -/
#guard_msgs in
example := late_agreement% twoInputs
/-- **An unsupported nested term** is refused by the reader of the source, before there is a text. -/
example : True := by
  fail_if_success have := late_agreement% nested
  trivial

/-- A text with a draw from a list. No query of the reader has it, and there is no rule for it. -/
def drawn : Option (Raw 0) := some (.pick true [false])
/--
error: late_agreement%: there is no rule for the text
-/
#guard_msgs (substring := true) in
example := late_agreement% oneSide for drawn

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.REP124Client.one_auto' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms one_auto
/-- info: 'Cleap.Tests.REP124Client.every_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms every_follows
/-- info: 'Cleap.Tests.REP124Client.every_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms every_count
/-- info: 'Cleap.Tests.REP124Client.outside_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms outside_count
/-- info: 'Cleap.Tests.REP124Client.no_proof' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms no_proof

end Cleap.Tests.REP124Client
