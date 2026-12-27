import Cleap.Bridge.REP125Read
import Cleap.Tests.REP106Client
import Cleap.Tests.REP125Queries

/-!
# Cleap.Tests.REP125Client: callers read by a program (step REP125)

doc/TASK-LEAN-AFTER-1147.md (#1203), "REP125"; `Cleap/Bridge/REP125Read.lean`; doc/reports/REPORT-REP125.md. The queries
are those of `Cleap/Tests/REP106Queries.lean` and `Cleap/Tests/REP125Queries.lean`, and this module imports them.

1. One layer: the texts that `caller%` reads are those written by hand in step REP106, and `called%` proves the
   statements that were proved by hand there. Step REP116's judgement takes them.
2. **Two calls against one result used twice**: the texts, the places, the counts, and that no proof mixes them up.
3. A map of numbers to places that isn't injective: refused, and what it would count.
4. Two and three layers: `stands%`, the places and the judgements.
5. What is refused, with the messages.
-/

namespace Cleap.Tests.REP125Client

open Cleap.REP31 (bits test)
open Cleap.REP35 (Raw)
open Cleap.REP51 (World bitTy)
open Cleap.REP56 (Body)
open Cleap.REP69 (count)
open Cleap.REP76 (ofTm ways reads nodes)
open Cleap.REP96 (Known Ref)
open Cleap.REP106 (Called outer sizes)
open Cleap.REP116
open Cleap.REP125
open Cleap.Tests.REP106Client (raws oneB twoB sharedB mixB afterB neverB passB)
open Cleap.Tests.REP106Client (oneS twoS sharedS mixS afterS neverS passS)
open Cleap.Tests.REP106Queries Cleap.Tests.REP125Queries
open KicsLean (Program Supply)

/-! ## One layer -/

def oneC := caller% one
def twoC := caller% two
def sharedC := caller% shared
def mixC := caller% mix
def afterC := caller% after
def neverC := caller% afterNever
def passC := caller% pass
def insideC := caller% inside
def aroundC := caller% around

/-- **The program reads the calls**: the texts of the definitions and of two callers, as step REP106 has
them by hand. -/
theorem read_two : twoC = ⟨[.or (.lit false) (.lit true)],
    .bind (.call 0) (.bind (.call 0) (.test (.var 1) (.test (.var 0) (.lit true) (.lit false)) (.lit false)))⟩ := rfl
theorem read_shared : sharedC = ⟨[.or (.lit false) (.lit true)],
    .bind (.call 0) (.test (.var 0) (.test (.lit true) (.lit true) (.lit false)) (.lit false))⟩ := rfl
/-- A call may stand where a match reads its bit, in a branch, and in an operand if it draws nothing. -/
theorem read_inside : insideC.body = .test (.call ⟨0, by decide⟩) (.call ⟨1, by decide⟩) (.lit false) := rfl
theorem read_around : aroundC.body = .bind (.or (.call ⟨0, by decide⟩) (.lit false))
    (.bind .free (.post (.eq (.var 0) (.call ⟨0, by decide⟩)) (.test (.var 1) (.call ⟨0, by decide⟩) (.lit false)))) :=
  rfl

/-- With the calls written out they are step REP106's longer texts. -/
theorem same_texts : oneC.body.inline oneC.raw = oneB.inline raws ∧ twoC.body.inline twoC.raw = twoB.inline raws ∧
    sharedC.body.inline sharedC.raw = sharedB.inline raws ∧ mixC.body.inline mixC.raw = mixB.inline raws ∧
    afterC.body.inline afterC.raw = afterB.inline raws ∧ neverC.body.inline neverC.raw = neverB.inline raws ∧
    passC.body.inline passC.raw = passB.inline raws := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The agreement of each generated caller with its text**, made by the program. -/
theorem one_called : Called one.L oneC.raw oneC.body := called% one
theorem two_called : Called two.L twoC.raw twoC.body := called% two
theorem shared_called : Called shared.L sharedC.raw sharedC.body := called% shared
theorem mix_called : Called mix.L mixC.raw mixC.body := called% mix
theorem after_called : Called after.L afterC.raw afterC.body := called% after
theorem never_called : Called afterNever.L neverC.raw neverC.body := called% afterNever
theorem pass_called : Called pass.L passC.raw passC.body := called% pass
theorem inside_called : Called inside.L insideC.raw insideC.body := called% inside
theorem around_called : Called around.L aroundC.raw aroundC.body := called% around

/-- The answer of a judgement, and the counts of `true` and `false`. -/
def told {t w : Bool → Nat} (j : Cleap.REP96.Judged t w) : Known × Nat × Nat :=
  (j.known, j.low true, j.low false)

section OneLayer

variable {c : Caller} {q : Program _root_.Bool.L} {o : Option (Raw 0)}

/-- **`callerJudge`'s premises are all made by programs**: the agreement by `called%`, and the text of `source%` by
computation. From fuel 1 and the node bound on the answer is `justified`, at every place. -/
theorem judged_all (h : Called q c.raw c.body) (ho : o.map Raw.given = some (c.body.inline c.raw))
    (hS : reads o = true) (s : Supply) (n : Nat) {budget : Nat} (hb : nodes o ≤ budget) :
    told (callerJudge h ho hS s (n + 1) budget) = (.justified, ways o true, ways o false) := by
  have hj := caller_enough h ho hS s n budget hb
  have hl := Cleap.REP96.Judged.low_justified _ hj
  exact Prod.ext hj (Prod.ext (hl true) (hl false))

end OneLayer

abbrev insideS := ofTm (source% inside)
abbrev aroundS := ofTm (source% around)

theorem two_judged (s : Supply) (n : Nat) :
    told (callerJudge two_called (o := twoS) rfl rfl s (n + 1) 7) = (.justified, 1, 3) :=
  judged_all _ _ _ s n (by decide)
theorem shared_judged (s : Supply) (n : Nat) :
    told (callerJudge shared_called (o := sharedS) rfl rfl s (n + 1) 3) = (.justified, 1, 1) :=
  judged_all _ _ _ s n (by decide)
theorem mix_judged (s : Supply) (n : Nat) :
    told (callerJudge mix_called (o := mixS) rfl rfl s (n + 1) 31) = (.justified, 6, 10) :=
  judged_all _ _ _ s n (by decide)
/-- By running the client. -/
theorem judged_runs : told (callerJudge two_called (o := twoS) rfl rfl [7, 4] 1 7) = (.justified, 1, 3) ∧
    told (callerJudge shared_called (o := sharedS) rfl rfl [7, 4] 1 3) = (.justified, 1, 1) ∧
    told (callerJudge around_called (o := aroundS) rfl rfl [2] 1 31) = (.justified, 1, 1) := by decide +kernel

/-! ## Two calls against one result used twice -/

/-- **Two calls have two places, and a shared result has one.** -/
theorem two_places : (twoC.body.paths (sizes twoC.raw) 0).1 = [[0, 0], [0, 1]] ∧
    (sharedC.body.paths (sizes sharedC.raw) 0).1 = [[0, 0]] := by decide

/-- The names of the choices on the way of `true`. -/
def trail : Ref → List Supply
  | .choice i _ alts => i.root :: trail (alts 1)
  | _ => []

/-- **Neither text is one of the other program**, so no producer can prove it. -/
theorem not_mixed : ¬ Called two.L sharedC.raw sharedC.body ∧ ¬ Called shared.L twoC.raw twoC.body := by
  constructor <;> intro h
  · have c := congrArg trail (h 1 .root); revert c; decide +kernel
  · have c := congrArg trail (h 1 .root); revert c; decide +kernel

/--
error: the text has a value here:
  Body.lit true
and the generated program has
  bit.L n (Supply.site 1 s)
-/
#guard_msgs in example : Called two.L sharedC.raw sharedC.body := called% two for sharedC
/--
error: the text has a `let` here:
  (Body.call ⟨0, ⋯⟩).bind
    ((Body.var ⟨1, ⋯⟩).test ((Body.var ⟨0, ⋯⟩).test (Body.lit true) (Body.lit false)) (Body.lit false))
and the generated program has
  shared.M1.L n (fun x => Bool.L.false)
    (fun x =>
      have d := Bool.L.true;
      shared.M2.L n (fun x => Bool.L.false) (fun x => Bool.L.true) d)
    x
-/
#guard_msgs in example : Called shared.L twoC.raw twoC.body := called% shared for twoC

/-! ## A map of numbers to places that isn't injective -/

/-- The longer text of `two`, and its two places at the root: the check takes them. -/
def twoText : Raw 0 := twoC.body.inline twoC.raw
theorem lay_right : (lay twoText [[0, 0], [0, 1]]).map (·.places) = some [[0, 0], [0, 1]] := by decide +kernel
/-- **The same place for both calls is refused**, and so are too few places and an empty one. -/
theorem lay_collapsed : (lay twoText [[0, 0], [0, 0]]).isNone = true := by rw [lay_twice (by decide)]; rfl
theorem lay_others : (lay twoText [[0, 0]]).isNone = true ∧ (lay twoText [[0, 0], []]).isNone = true := by
  decide +kernel

/-- The program `two` with its two draws under any two names. -/
def twoAt (a b : Supply) : Ref :=
  test (test .true .false 1 (bits (Supply.id b) [false, true])) .false 1 (bits (Supply.id a) [false, true])
/-- What the client of step REP69 counts: exact or not, `true`, `false`. -/
def counted (l : List Supply) (t : Ref) : Bool × Nat × Nat :=
  let c := count (l.map (·, bitTy)) Cleap.REP31.bit (fun _ _ => t) 1 7
  (c.exact, c.low true, c.low false)
/-- **Why**: with the right names it is the caller, and has 1 and 3. With one name for both it is counted as exact too,
with 1 and 1, the numbers of `shared`. -/
theorem collapsed_counts : trail (twoAt [0, 0] [0, 1]) = trail (outer twoC.raw 1 1 twoC.body .root) ∧
    counted [[0, 0], [0, 1]] (twoAt [0, 0] [0, 1]) = (true, 1, 3) ∧
    counted [[0, 0]] (twoAt [0, 0] [0, 0]) = (true, 1, 1) := by decide +kernel

/-! ## Two and three layers -/

def twiceU := layers% twice
def onceU := layers% once
def depthsU := layers% depths
def threeU := layers% three

/-- **The generated programs stand for their texts**, with all layers written out. -/
theorem twice_stands : Stands twice.L twiceU := stands% twice
theorem once_stands : Stands once.L onceU := stands% once
theorem depths_stands : Stands depths.L depthsU := stands% depths
theorem three_stands : Stands three.L threeU := stands% three
/-- One layer and none are cases of it. -/
theorem fewer_stand : Stands two.L (layers% two) ∧ Stands bit.L (layers% bit) ∧
    Stands (fun n _ => yes.L n) (layers% yes) :=
  ⟨stands% two, stands% bit, stands% yes⟩

abbrev twiceS := ofTm (source% twice)
abbrev onceS := ofTm (source% once)
abbrev depthsS := ofTm (source% depths)
abbrev threeS := ofTm (source% three)

/-- Those texts are what `source%` reads. -/
theorem twice_text : twiceS.map Raw.given = some twiceU.text := rfl
theorem once_text : onceS.map Raw.given = some onceU.text := rfl
theorem depths_text : depthsS.map Raw.given = some depthsU.text := rfl
theorem three_text : threeS.map Raw.given = some threeU.text := rfl
/-- And their last step reads the result. -/
theorem layers_read : reads twiceS = true ∧ reads onceS = true ∧ reads depthsS = true ∧ reads threeS = true := by
  decide +kernel

/-- **The places**: the number in the innermost definition first, then those of the calls around it. Two calls of `two`
have four, one shared result of `two` has two. In `depths` the two calls of `bit` are apart, at different depths. -/
theorem layer_places : twiceU.places = [[0, 0, 0], [0, 1, 0], [0, 0, 1], [0, 1, 1]] ∧
    onceU.places = [[0, 0, 0], [0, 1, 0]] ∧ depthsU.places = [[0, 0, 0], [1], [0, 2]] ∧
    threeU.places = [[0, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 1], [1, 1], [0, 2, 1]] := by decide +kernel

/-- At every place, positive fuel and budget from the node bound on. -/
theorem layers_all {q : Program _root_.Bool.L} {u : Laid} {o : Option (Raw 0)} (h : Stands q u)
    (ho : o.map Raw.given = some u.text) (hS : reads o = true) (s : Supply) (n : Nat) {budget : Nat}
    (hb : nodes o ≤ budget) : told (h.judge ho hS s (n + 1) budget) = (.justified, ways o true, ways o false) := by
  have hj := h.enough ho hS s n budget hb
  have hl := Cleap.REP96.Judged.low_justified _ hj
  exact Prod.ext hj (Prod.ext (hl true) (hl false))

theorem twice_judged (s : Supply) (n : Nat) :
    told (twice_stands.judge twice_text layers_read.1 s (n + 1) 31) = (.justified, 1, 15) :=
  layers_all _ _ _ s n (by decide +kernel)
theorem once_judged (s : Supply) (n : Nat) :
    told (once_stands.judge once_text layers_read.2.1 s (n + 1) 7) = (.justified, 1, 3) :=
  layers_all _ _ _ s n (by decide +kernel)
theorem depths_judged (s : Supply) (n : Nat) :
    told (depths_stands.judge depths_text layers_read.2.2.1 s (n + 1) 15) = (.justified, 4, 4) :=
  layers_all _ _ _ s n (by decide +kernel)
theorem three_judged (s : Supply) (n : Nat) :
    told (three_stands.judge three_text layers_read.2.2.2 s (n + 1) 63) = (.justified, 4, 28) :=
  layers_all _ _ _ s n (by decide +kernel)

/-- **By running**, below the root. At fuel 0 the match on the unknown of `depths` is cut, and the answer is not
`justified`. -/
theorem layers_run : told (three_stands.judge three_text layers_read.2.2.2 [2] 1 63) = (.justified, 4, 28) ∧
    told (depths_stands.judge depths_text layers_read.2.2.1 [2] 0 15) = (.explored, 0, 0) ∧
    (told (three_stands.judge three_text layers_read.2.2.2 [2] 1 5)).1 = .bounds := by decide +kernel

/-! ## What is refused -/

/-- info: a second layer: `Cleap.Tests.REP106Queries.two` has calls itself. Use `layers%` and `stands%` -/
#guard_msgs in #check_failure (called% twice)
/-- info: a call with arguments isn't in the fragment: `Cleap.Tests.REP125Queries.flip` -/
#guard_msgs in #check_failure (called% withArgument)
/-- info: a call whose result isn't a bit isn't in the fragment: `Cleap.Tests.REP125Queries.light` -/
#guard_msgs in #check_failure (stands% otherResult)
/-- info: `Cleap.Tests.REP125Queries.flip` has parameters -/
#guard_msgs in #check_failure (called% flip)
/--
info: the text of `Cleap.Tests.REP125Queries.below` is
outside the fragment. Two causes are draws below `<|>` or `=:=`, and draws in both branches of
a match. The draws of a definition count as well
-/
#guard_msgs (whitespace := lax) in #check_failure (called% below)
/--
info: the text of `Cleap.Tests.REP125Queries.eitherBranch` is
outside the fragment. Two causes are draws below `<|>` or `=:=`, and draws in both branches of
a match. The draws of a definition count as well
-/
#guard_msgs (whitespace := lax) in #check_failure (stands% eitherBranch)
/-- info: `Cleap.Tests.REP106Queries.bit` makes no calls: use `agreement%` of step REP76 -/
#guard_msgs in #check_failure (called% bit)
/-- info: `trail` is not a `@[logic]` definition -/
#guard_msgs in #check_failure (called% trail)

/-- The result of `pass` isn't read, so there is no judgement: the check `reads` is a premise. -/
theorem unread : reads passS = false := by decide

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP125.deep_trans' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP125.deep_trans
/-- info: 'Cleap.REP125.Stands.setting' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP125.Stands.setting
/-- info: 'Cleap.REP125.Stands.enough' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP125.Stands.enough
/-- info: 'Cleap.REP125.lay_twice' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP125.lay_twice
/-- info: 'Cleap.Tests.REP125Client.mix_called' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mix_called
/-- info: 'Cleap.Tests.REP125Client.three_stands' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms three_stands
/-- info: 'Cleap.Tests.REP125Client.three_judged' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms three_judged

end Cleap.Tests.REP125Client
