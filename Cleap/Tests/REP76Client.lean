import Cleap.Bridge.REP76Agree
import Cleap.Tests.REP67Queries
import Cleap.Tests.REP76Queries

/-!
# Cleap.Tests.REP76Client: counts for new queries, with no proof by hand (step REP76)

doc/TASK-LEAN-AFTER-867.md, "REP76"; `Cleap/Bridge/REP76Agree.lean`; doc/reports/REPORT-REP76.md. The queries are in
`Cleap/Tests/REP76Queries.lean` and `Cleap/Tests/REP67Queries.lean`, and this module imports them.

1. The agreement of nine generated queries with their sources, each by `agreement% q`. Two are uniform in a bit from outside.
2. Their counts, at every place, positive fuel and budget from a bound on. The numbers come from the source,
   and no run is computed.
3. What is refused, and where: another sharing point, by the program and by a theorem; a last match in the wrong place, by the
   check `reads`; another world, at the count; a query outside the fragment, by the reader's translation `ofTm`.
-/

namespace Cleap.Tests.REP76Client

open Cleap.REP24 Cleap.REP31 Cleap.REP35 Cleap.REP67 Cleap.REP76
open Cleap.Tests.REP76Queries Cleap.Tests.REP67Queries
open KicsLean (Program Supply)

/-! ## The generated proofs -/

abbrev echoS := ofTm (source% echo)
abbrev againS := ofTm (source% again)
abbrev oneS := ofTm (source% oneDraw)
abbrev twoS := ofTm (source% twoDraws)
abbrev wrongS := ofTm (source% wrongMatch)
abbrev orS (b : Bool) := at1 b (ofTm (source% orInput))
abbrev equalS (b : Bool) := at1 b (ofTm (source% equalInput))
/-- The programs with an input, for a bit given to them. -/
abbrev orAt (b : Bool) : Program _root_.Bool.L := fun n s => orInput.L n s («public» b)
abbrev equalAt (b : Bool) : Program _root_.Bool.L := fun n s => equalInput.L n s («public» b)

theorem echo_follows : Follows echo.L echoS := agreement% echo
theorem again_follows : Follows again.L againS := agreement% again
theorem one_follows : Follows oneDraw.L oneS := agreement% oneDraw
theorem two_follows : Follows twoDraws.L twoS := agreement% twoDraws
theorem or_follows : ∀ b, Follows (orAt b) (orS b) := agreement% orInput
theorem equal_follows : ∀ b, Follows (equalAt b) (equalS b) := agreement% equalInput
/-- The proof exists for a last match in the wrong place too. The count is refused below. -/
theorem wrong_follows : Follows wrongMatch.L wrongS := agreement% wrongMatch

/-- Two queries of step REP67, whose proofs were written by hand there. -/
theorem equalRead_follows : Follows equalRead.L (ofTm (source% equalRead)) := agreement% equalRead
theorem selfDiffers_follows : Follows selfDiffers.L (ofTm (source% selfDiffers)) := agreement% selfDiffers

/-! ## The counts, without a run -/

/-- What the client sees: the assignments that the answers `v` of a round stand for, in the world of the text `o`. -/
abbrev counted (o : Option (Raw 0)) (q : Program _root_.Bool.L) (s : Supply) (n budget : Nat) (v : Bool) : Nat :=
  total _root_.Bool.L.refIso (world o s) (started q s) n budget v

/-- **Sharing**: `z` is one value in both of its uses. -/
theorem echo_count (s : Supply) (n : Nat) {budget : Nat} (hb : 7 ≤ budget) (v : Bool) :
    counted echoS echo.L s (n + 1) budget v = if v then 1 else 2 :=
  (echo_follows.count (by decide) s n hb v).trans (by revert v; decide)

/-- **Substitution**: `x` is still the same bit below the match that read it. -/
theorem again_count (s : Supply) (n : Nat) {budget : Nat} (hb : 3 ≤ budget) (v : Bool) :
    counted againS again.L s (n + 1) budget v = 1 :=
  (again_follows.count (by decide) s n hb v).trans (by revert v; decide)

theorem one_count (s : Supply) (n : Nat) {budget : Nat} (hb : 3 ≤ budget) (v : Bool) :
    counted oneS oneDraw.L s (n + 1) budget v = if v then 0 else 2 :=
  (one_follows.count (by decide) s n hb v).trans (by revert v; decide)

/-- **A last demand, uniform in the bit from outside.** -/
theorem or_count (b : Bool) (s : Supply) (n : Nat) {budget : Nat} (hb : 7 ≤ budget) (v : Bool) :
    counted (orS b) (orAt b) s (n + 1) budget v = if v = b then 3 else 1 :=
  ((or_follows b).count (by revert b; decide) s n (by cases b <;> exact hb) v).trans (by revert v; revert b; decide)

/-- **A check from outside**: the runs at one place give these numbers. Nothing above uses this. -/
theorem runs : (∀ v, counted echoS echo.L .root 1 7 v = if v then 1 else 2) ∧ (∀ v, counted againS again.L .root 1 3 v = 1) ∧
    (∀ v, counted oneS oneDraw.L .root 1 3 v = if v then 0 else 2) ∧
    (∀ b v, counted (orS b) (orAt b) .root 1 7 v = if v = b then 3 else 1) := by decide +kernel

/-! ## Another sharing point: refused by the program, and false -/

/--
error: agreement%: the text has a `let` here:
-/
#guard_msgs (substring := true) in
example := agreement% oneDraw for twoS
/--
error: agreement%: the text has a value here:
-/
#guard_msgs (substring := true) in
example := agreement% twoDraws for oneS

/-- Below the first choice, on the side of `true`. -/
def onTrue : KicsLean.Bool.L → KicsLean.Bool.L
  | .choice _ _ alts => alts 1
  | t => t
def isValue : KicsLean.Bool.L → Bool
  | .false | .true => true
  | _ => false

/-- **No proof could be found**: once `x` is known, `x` against itself is a value, and `x` against `y` is another choice. -/
theorem other_sharing : ¬ Follows oneDraw.L twoS ∧ ¬ Follows twoDraws.L oneS := by
  constructor
  · intro ⟨r, hr, h⟩
    cases hr
    have c := congrArg (fun t => isValue (onTrue t)) (h 1 .root)
    revert c; decide +kernel
  · intro ⟨r, hr, h⟩
    cases hr
    have c := congrArg (fun t => isValue (onTrue t)) (h 1 .root)
    revert c; decide +kernel

/-! ## A last match in the wrong place: refused by the check on the text -/

/-- The proof of agreement exists, and `reads` is false. The count would be wrong: 0 and 4, where the source has 2 and 2. -/
theorem wrong_match : reads wrongS = false ∧ (∀ v, ways wrongS v = 2) ∧
    (∀ v, counted wrongS wrongMatch.L .root 1 7 v = if v then 0 else 4) := by decide +kernel

/-- A match is there in `equalInput` as well, but not on the result. -/
theorem equal_open : ∀ b, reads (equalS b) = false := by decide

/-! ## Another world: refused at the count -/

/-- The agreement doesn't speak of a world. **The world of another text gives other counts**: 4 for 2 with a draw too many, and 1
for 2 with a draw too few. The theorem has the right world in its statement, so it can't be used for these. -/
theorem other_world : counted twoS oneDraw.L .root 1 7 false = 4 ∧ ways oneS false = 2 ∧
    counted oneS twoDraws.L .root 1 7 true = 1 ∧ ways twoS true = 2 := by decide +kernel

example (s : Supply) : True := by
  fail_if_success
    have : counted twoS oneDraw.L s 1 7 false = ways oneS false := one_follows.count (by decide) s 0 (by decide) false
  have : counted oneS oneDraw.L s 1 7 false = ways oneS false := one_follows.count (by decide) s 0 (by decide) false
  trivial

/-! ## Outside the fragment: refused by the translation of the reader's term -/

/--
error: agreement%: the text is outside the fragment:
-/
#guard_msgs (substring := true) in
example := agreement% bothBranches
/--
error: agreement%: the text is outside the fragment:
-/
#guard_msgs (substring := true) in
example := agreement% drawBelow
/-- The library's reader takes no match whose bit is itself a match, unless that has a name. -/
example : True := by
  fail_if_success have := agreement% orElse
  trivial

/-- The text that `ofTm` would give for `bothBranches` without its check. -/
def bothR : Raw 0 := .bind .free (.test (.var 0) (.or (.lit false) (.lit true)) (.or (.lit false) (.lit true)))
def label : KicsLean.Bool.L → Option KicsLean.ID
  | .choice i _ _ => some i
  | _ => none

/-- **The check is needed**: the generator numbers the branch for `false` first, and the text the branch for `true`. -/
theorem both_differs : ¬ Agrees _root_.Bool.L.refIso bothBranches.L bothR.given := by
  intro h
  have c := congrArg (fun t => label (onTrue t)) (h 1 .root)
  revert c; decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP35.Raw.given_ways' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP35.Raw.given_ways
/-- info: 'Cleap.REP76.Follows.count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP76.Follows.count
/-- info: 'Cleap.REP76.Sim.test' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.REP76.Sim.test
/-- info: 'Cleap.Tests.REP76Client.echo_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms echo_follows
/-- info: 'Cleap.Tests.REP76Client.or_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms or_follows
/-- info: 'Cleap.Tests.REP76Client.equal_follows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms equal_follows
/-- info: 'Cleap.Tests.REP76Client.echo_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms echo_count
/-- info: 'Cleap.Tests.REP76Client.again_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms again_count
/-- info: 'Cleap.Tests.REP76Client.one_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms one_count
/-- info: 'Cleap.Tests.REP76Client.or_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms or_count
/-- info: 'Cleap.Tests.REP76Client.other_sharing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms other_sharing
/-- info: 'Cleap.Tests.REP76Client.both_differs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms both_differs

end Cleap.Tests.REP76Client
