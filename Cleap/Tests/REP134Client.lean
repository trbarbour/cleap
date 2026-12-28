import Cleap.Bridge.REP134Read
import Cleap.Std.Add
import Cleap.Tests.REP107Queries
import Cleap.Tests.REP115Client
import Cleap.Tests.REP124Queries
import Cleap.Tests.REP134Queries

/-!
# Cleap.Tests.REP134Client: a match on an expression with a match in it, from the query to its counts (step REP134)

doc/TASK-LEAN-AFTER-1201.md, "REP134"; `Cleap/Bridge/REP134Read.lean`; doc/reports/REPORT-REP134.md. The queries are in
`Cleap/Tests/REP134Queries.lean` and in those of steps REP107, REP115 and REP124. This module imports them.

1. The text that `nested%` reads. `source%` reads the same term, since step REP145 also for nested matches.
2. The agreement with the generated program, by `nested_agreement%`, the labels, and the typed counts from runs. One query is
   counted for both bits from outside.
3. **A count isn't a name**: a program with two labels exchanged has every count right, and there is no proof for it.
4. A collision, a captured name, and what is still refused.
-/

namespace Cleap.Tests.REP134Client

open Cleap.REP35 (Raw)
open Cleap.REP51 (World)
open Cleap.REP76 (at1 ways nodes «public»)
open Cleap.REP91 (refer)
open Cleap.REP101 (LateFollows textOf)
open Cleap.REP115 (Own countLate countLate_enough countLate_exact lateWorldOf)
open Cleap.REP124
open Cleap.REP134
open Cleap.Tests.REP101Client (trace)
open Cleap.Tests.REP115Client (moved unknowns bitsAt said raw)
open Cleap.Tests.REP107Queries Cleap.Tests.REP115Queries Cleap.Tests.REP124Queries Cleap.Tests.REP134Queries
open KicsLean (Program Supply NonDet)

/-! ## The reader -/

/-! `source%` takes the annotations off itself, so it reads what `nested%` reads. -/
example : textOf (source% nested) = textOf (nested% nested) := rfl
example : textOf (source% branchDraw) = textOf (nested% branchDraw) := rfl

abbrev nestedS := textOf (nested% nested)
abbrev shadowS := textOf (nested% shadow)
abbrev apartS := textOf (nested% apart)
abbrev branchS := textOf (nested% branchDraw)
abbrev namedS := textOf (nested% named)
abbrev threeS := textOf (nested% three)
abbrev outsideS (b : Bool) := at1 b (textOf (nested% outsideIn))
abbrev outsideAt (b : Bool) : Program Own := fun n s => outsideIn.L n s («public» b)

/-- **The scopes.** In `shadow` the inner match reads the inner unknown, and the branch after it reads the outer one. That is the
text of `apart`, where each has a name of its own. -/
theorem scopes : shadowS = some (.bind .free (.test (.bind .free (.test (.var 0) (.lit false) (.lit true)))
      (.post (.var 0) (.lit true)) (.lit false))) ∧
    nestedS = some (.bind .free (.test (.bind .free (.test (.var 0) (.var 1) (.lit true))) (.lit true) (.lit false))) ∧
    shadowS = apartS := ⟨rfl, rfl, rfl⟩

/-- **Where `source%` reads a query, the term is the same.** -/
theorem same_terms : (nested% every) = source% every ∧ (nested% outside) = source% outside ∧
    (nested% oneSide) = source% oneSide ∧ (nested% deeper) = source% deeper ∧ (nested% hopeless) = source% hopeless ∧
    (nested% refused) = source% refused ∧ (nested% named) = source% named := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## The generated proofs -/

theorem nested_follows : LateFollows nested.L nestedS := nested_agreement% nested
theorem shadow_follows : LateFollows shadow.L shadowS := nested_agreement% shadow
theorem apart_follows : LateFollows apart.L apartS := nested_agreement% apart
theorem branch_follows : LateFollows branchDraw.L branchS := nested_agreement% branchDraw
theorem named_follows : LateFollows named.L namedS := nested_agreement% named
theorem three_follows : LateFollows three.L threeS := nested_agreement% three
theorem outside_follows : ∀ b, LateFollows (outsideAt b) (outsideS b) := nested_agreement% outsideIn
/-- Also where nothing is nested. -/
example : LateFollows every.L (textOf (source% every)) := nested_agreement% every

/-! ## Labels and counts -/

/-- **The labels.** In `branchDraw` the unknown in one branch of the inner match has 1 in the text and 3 in the program. -/
theorem labels : moved nestedS = [0, 1] ∧ moved shadowS = [0, 1] ∧ moved branchS = [0, 3, 2, 1, 4] ∧
    moved threeS = [0, 1, 2] ∧ moved (outsideS true) = [0, 1, 2, 3, 4] ∧
    unknowns branchS = [0, 1, 3, 4] ∧ lateWorldOf branchS = bitsAt [0, 3, 1, 4] := by decide +kernel

/-- **The counts from runs in the typed worlds**: exact, and the text's. -/
theorem runs : said nested.L nestedS (bitsAt [0, 1]) 0 60 = .counted true 3 1 ∧
    said shadow.L shadowS (bitsAt [0, 1]) 0 60 = .counted true 1 2 ∧
    said branchDraw.L branchS (bitsAt [0, 3, 1, 4]) 0 60 = .counted true 4 2 ∧
    said three.L threeS (bitsAt [0, 1, 2]) 0 60 = .counted true 1 6 ∧
    said (outsideAt true) (outsideS true) (bitsAt [0, 1, 3, 4]) 0 60 = .counted true 9 0 ∧
    said (outsideAt false) (outsideS false) (bitsAt [0, 1, 3, 4]) 0 60 = .counted true 1 8 ∧
    [nestedS, shadowS, branchS, threeS, outsideS true, outsideS false].map (fun o => (ways o true, ways o false)) =
      [(3, 1), (1, 2), (4, 2), (1, 6), (9, 0), (1, 8)] := by decide +kernel

/-- **By the theorems**: a query with draws in the inner and the outer match is counted exactly at every positive fuel. -/
theorem branch_count (n : Nat) {budget : Nat} (hb : 31 ≤ budget) :
    ∃ c, countLate branchDraw.L branchS (lateWorldOf branchS) n budget = .ok c ∧ ∀ v, c.low v = if v then 4 else 2 := by
  obtain ⟨c, hc, he⟩ := countLate_enough branch_follows (by decide +kernel) n (Nat.le_trans (by decide +kernel) hb)
  exact ⟨c, hc, fun v => (countLate_exact branch_follows hc he v).trans (by revert v; decide +kernel)⟩

/-- **For both bits from outside**, at every positive fuel, in one world. -/
theorem outside_count (b : Bool) (n : Nat) {budget : Nat} (hb : 31 ≤ budget) :
    ∃ c, countLate (outsideAt b) (outsideS b) (bitsAt [0, 1, 3, 4]) n budget = .ok c ∧
      ∀ v, c.low v = if b then (if v then 9 else 0) else (if v then 1 else 8) := by
  obtain ⟨c, hc, he⟩ := countLate_enough (outside_follows b) (by revert b; decide +kernel) n
    (Nat.le_trans (by revert b; decide +kernel) hb)
  have hW : ∀ b, lateWorldOf (outsideS b) = bitsAt [0, 1, 3, 4] := by decide +kernel
  have hw : ∀ b v, ways (outsideS b) v = if b then (if v then 9 else 0) else (if v then 1 else 8) := by decide +kernel
  rw [hW b] at hc
  exact ⟨c, hc, fun v => (countLate_exact (outside_follows b) hc he v).trans (hw b v)⟩

/-- **A name for the shared bit changes nothing that can be seen**: another text, with the same labels, counts and answers. -/
theorem named_same : namedS ≠ branchS ∧ moved namedS = moved branchS ∧ (∀ v, ways namedS v = ways branchS v) ∧
    trace (refer named.L) = trace (refer branchDraw.L) := ⟨nofun, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## A count isn't a name -/

/-- `apart` with labels of one's choice for the outer and the inner unknown. The generator has 0 and 1. -/
local macro "placed% " x:num y:num : term => `(fun n s =>
  let x : Own := NonDet.hole (Supply.idAt $x s)
  apart.M2.L n (fun _ => _root_.Bool.L.false) (fun _ => KicsLean.ensure.L n x.toRef _root_.Bool.L.true)
    (let y := NonDet.hole (Supply.idAt $y s)
     apart.M1.L n (fun _ => _root_.Bool.L.true) (fun _ => _root_.Bool.L.false) y))

/-- The copy is right with the generator's labels. -/
theorem copy_right : (placed% 0 1) = apart.L := rfl

/-- **The labels exchanged.** -/
def exchanged.L : Program Own := placed% 1 0
/-- **A collision**: both unknowns have one label. -/
def collided.L : Program Own := placed% 0 0

/-- **With the labels exchanged the counts are still right**, since both unknowns are bits. **There is no proof of the
agreement**: the answers bind other names. A collision changes the counts too, and the raw client calls them exact. -/
theorem names_and_counts : raw (refer apart.L) (bitsAt [0, 1]) = (true, 1, 2) ∧
    raw (refer exchanged.L) (bitsAt [0, 1]) = (true, 1, 2) ∧ ¬ LateFollows exchanged.L apartS ∧
    raw (refer collided.L) (bitsAt [0, 1]) = (true, 0, 2) ∧ ¬ LateFollows collided.L apartS := by
  have no {q : Program Own} (h : trace (refer q) ≠ trace (refer apart.L)) : ¬ LateFollows q apartS := by
    intro ⟨r, hr, hq⟩
    obtain ⟨_, e, ha⟩ := apart_follows
    cases hr.symm.trans e
    exact h (congrArg trace (funext fun n => funext fun s => (hq n s).trans (ha n s).symm))
  exact ⟨by decide +kernel, by decide +kernel, no (by decide +kernel), by decide +kernel, no (by decide +kernel)⟩

/--
error: late_agreement%: the text has an unknown with the label 0 here:
-/
#guard_msgs (substring := true) in
example := late_agreement% exchanged for apartS
/--
error: late_agreement%: the text has an unknown with the label 1 here:
-/
#guard_msgs (substring := true) in
example := late_agreement% collided for apartS

/-- The text of `shadow` if the inner match read the outer unknown. -/
def captured : Option (Raw 0) :=
  some (.bind .free (.test (.bind .free (.test (.var 1) (.lit false) (.lit true)))
    (.post (.var 0) (.lit true)) (.lit false)))

/-- It would give no answer `true` at all. -/
theorem captured_counts : ways captured true = 0 ∧ ways shadowS true = 1 := by decide +kernel

/-- **A text with a captured name is refused.** So a mistake of the reader would be found. -/
example : True := by
  fail_if_success have := late_agreement% shadow for captured
  trivial
/--
error: late_agreement%: the text has a variable here:
-/
#guard_msgs (substring := true) in
example := late_agreement% shadow for captured

/-! ## Still refused -/

/-- **The result must be read.** If it can be the unknown itself, the agreement holds, and the client still refuses to count. -/
theorem left_open : LateFollows leftOpen.L (textOf (nested% leftOpen)) ∧
    said leftOpen.L (textOf (nested% leftOpen)) (bitsAt [0, 1]) 0 60 = .refused .unread :=
  ⟨nested_agreement% leftOpen, by decide +kernel⟩

/-- The reader's own reason is given now, and not the annotation. -/
example : True := by
  fail_if_success have := nested% twoAtOnce
  trivial
/--
error: source%: only a `match` on one scrutinee is in the fragment
-/
#guard_msgs (substring := true) in
example := nested% twoAtOnce
/--
error: late_agreement%: the query has no text in the fragment:
-/
#guard_msgs (substring := true) in
example := nested_agreement% pairIn
/-- error: nested%: `Cleap.Tests.REP134Queries.twoIn` has more than one input -/
#guard_msgs in
example := nested_agreement% twoIn
/-- error: nested%: `Cleap.Tests.REP134Queries.noDraw` draws nothing -/
#guard_msgs in
example := nested_agreement% noDraw
/--
error: source%: `Cleap.Std.add` is recursive; a recursion is read at its calls (as `recNat`), not on its own
-/
#guard_msgs in
example := nested% Cleap.Std.add
/-- error: nested%: `missing` is not a `@[logic]` definition -/
#guard_msgs in
example := nested% missing

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.REP134Client.branch_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms branch_count
/-- info: 'Cleap.Tests.REP134Client.outside_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms outside_count
/-- info: 'Cleap.Tests.REP134Client.names_and_counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms names_and_counts
/-- info: 'Cleap.Tests.REP134Client.same_terms' does not depend on any axioms -/
#guard_msgs in #print axioms same_terms

end Cleap.Tests.REP134Client
