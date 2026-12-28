import Cleap.Bridge.REP124Auto
import Cleap.Bridge.REP133Text
import Cleap.Tests.REP107Queries
import Cleap.Tests.REP115Queries
import Cleap.Tests.REP123Queries
import Cleap.Tests.REP124Queries
import Cleap.Tests.REP133Queries

/-!
# Cleap.Tests.REP133Client: failing paths from the text of a query (step REP133)

doc/TASK-LEAN-AFTER-1201.md, "REP133"; `Cleap/Bridge/REP133Text.lean`; doc/reports/REPORT-REP133.md. The generated queries are in
`Cleap/Tests/REP133Queries.lean` and in those of steps REP107, REP115, REP123 and REP124. This module imports them.

1. `hopeless` of step REP107 at two fuels, with its cut. Nothing is proved by hand about it.
2. `hopeful`: the same search, but the branch is live.
3. **An indirect clash** through two equalities, and a failing path that has an equality in it.
4. Queries that draw in branches.
5. `wide` of step REP123: a world of 2 ^ 28 assignments, and none is visited.
6. **The controls**: the plain sum without disjointness, entries written one after the other, and a path of a live branch.
-/

namespace Cleap.Tests.REP133Client

open Cleap.REP24 (round)
open Cleap.REP31 (bit)
open Cleap.REP35 (Raw)
open Cleap.REP51 (size)
open Cleap.REP59 (mass)
open Cleap.REP69 (count)
open Cleap.REP76 (ways reads)
open Cleap.REP101 (LateFollows textOf)
open Cleap.REP107 (Dead Never Point)
open Cleap.REP114 (Interval)
open Cleap.REP115 (lateWorldOf lateRefined late_setting)
open Cleap.REP123 Cleap.REP133
open Cleap.Tests.REP107Queries Cleap.Tests.REP115Queries Cleap.Tests.REP123Queries Cleap.Tests.REP124Queries
open Cleap.Tests.REP133Queries
open KicsLean (DecisionMap Decision Supply ID Program)

abbrev hopelessS := textOf (source% hopeless)
abbrev hopefulS := textOf (source% hopeful)
abbrev refusedS := textOf (source% refused)
abbrev clashS := textOf (source% clash)
abbrev noClashS := textOf (source% noClash)
abbrev behindS := textOf (source% behind)
abbrev everyS := textOf (source% every)
abbrev wideS := textOf (source% wide)

theorem hopeless_follows : LateFollows hopeless.L hopelessS := late_agreement% hopeless
theorem hopeful_follows : LateFollows hopeful.L hopefulS := late_agreement% hopeful
theorem refused_follows : LateFollows refused.L refusedS := late_agreement% refused
theorem clash_follows : LateFollows clash.L clashS := late_agreement% clash
theorem noClash_follows : LateFollows noClash.L noClashS := late_agreement% noClash
theorem behind_follows : LateFollows behind.L behindS := late_agreement% behind
theorem every_follows : LateFollows every.L everyS := late_agreement% every
theorem wide_follows : LateFollows wide.L wideS := late_agreement% wide

/-- The entry that gives the draw `k` its first or second alternative. -/
def is (k : Nat) (v : Bool) : ID × Decision := (name k, .ctor v.toNat 0)
/-- The entry that makes two draws equal. -/
def eqs (i j : Nat) : ID × Decision := (name i, .alias (name j))

/-- What the client says: the interval of `true`, that of `false`, and whether it has a proof that they are the counts. -/
structure Said where
  yes : Nat × Nat
  no : Nat × Nat
  exact : Bool
  deriving DecidableEq

def Said.of {text : Bool → Nat} (i : Interval text) : Said :=
  ⟨(i.low true, i.high true), (i.low false, i.high false), i.exact?.isSome⟩

/-- The numbers of a text: its assignments, those with `true`, with `false`, and those of the failing paths. -/
def books (o : Option (Raw 0)) : Nat × Nat × Nat × Nat :=
  (size (lateWorldOf o) [], ways o true, ways o false, mass (lateWorldOf o) (textFailures o))

/-! ## A cut -/

/-- **One path for all that fails in `hopeless`**: `c` is `false`. The branch with the cut match and the empty branch both give
nothing, so `d` and `x` aren't on it. -/
theorem hopeless_path : textFailures hopelessS = [[is 0 false]] ∧ books hopelessS = (8, 2, 2, 4) := by decide +kernel

/-- **At fuel 0 a match is cut, and at fuel 1 none is. The interval is closed at both**, by the same failures. The search alone
has closed 2 assignments at fuel 0 and 4 at fuel 1. -/
theorem hopeless_rows :
    [0, 1].map (fun n => (count (lateWorldOf hopelessS) bit (lateRefined hopeless_follows).run n 60).reply.flags.narrowingCut) =
      [true, false] ∧
    [0, 1].map (fun n => Said.of (textInterval hopeless_follows rfl n 60)) = [⟨(2, 2), (2, 2), true⟩, ⟨(2, 2), (2, 2), true⟩] ∧
    [0, 1].map (fun n => (Dead.search (late_setting hopeless_follows rfl).typed n 60).mass) = [2, 4] := by decide +kernel

/-! ## A live branch -/

/-- **`hopeful` differs in one bit.** Its cut match can succeed, so only a part of that branch is listed. -/
theorem hopeful_paths : textFailures hopefulS = [[is 2 false, is 1 false, is 0 false], [is 1 true, is 0 false]] ∧
    books hopefulS = (8, 3, 2, 3) := by decide +kernel

/-- **At fuel 0 the interval stays open for `false`**: one assignment with `true` hasn't been counted. It is closed at fuel 1. -/
theorem hopeful_rows : [0, 1].map (fun n => Said.of (textInterval hopeful_follows rfl n 60)) =
    [⟨(2, 3), (2, 3), false⟩, ⟨(3, 3), (2, 2), true⟩] := by decide +kernel

/-- **No list of failing paths has the path of the live branch**, whoever proves it: with the other path it would have 4
assignments, and no set of failures has more than 3. -/
theorem live_refused (h : ∀ D ∈ [[is 0 false]], ∀ x : Point (lateWorldOf hopefulS), on D x = true →
    Never (lateWorldOf hopefulS) (lateRefined hopeful_follows) x) : False := by
  have h₁ := text_full hopeful_follows (failing _ h)
  have hW := ((late_setting hopeful_follows rfl).typed 0).nodup
  rw [text_mass, mass_failing hW (by decide +kernel) h, show cover (lateWorldOf hopefulS) [] [[is 0 false]] = 4 by decide +kernel,
    show mass (lateWorldOf hopefulS) (textFailures hopefulS) = 3 by decide +kernel] at h₁
  exact absurd h₁ (by decide)

/-! ## Equalities -/

/-- **An indirect clash.** `x = y`, `y = z`, `x` is `true` and `z` is `false`: the whole branch is one failing path. With `z` as
`true` one of its 8 assignments succeeds. -/
theorem clash_paths : textFailures clashS = [[is 0 false]] ∧ books clashS = (16, 4, 4, 8) ∧ books noClashS = (16, 5, 4, 7) := by
  decide +kernel

/-- The entries of that branch have no unknown with two values. **The path that they make doesn't exist all the same**, and
written one after the other they would seem to have an assignment. -/
theorem clash_meet : meet [eqs 2 3, eqs 1 2] [is 1 true, is 3 false] = none ∧
    size (lateWorldOf clashS) ([is 1 true, is 3 false] ++ [eqs 2 3, eqs 1 2]) = 2 := by decide +kernel

/-- At fuel 0 the match on `y` in the other branch is cut, so nothing has been counted, and 8 are left for each value. At fuel 1
the interval is closed. -/
theorem clash_rows : [0, 1].map (fun n => Said.of (textInterval clash_follows rfl n 60)) =
    [⟨(0, 8), (0, 8), false⟩, ⟨(4, 4), (4, 4), true⟩] := by decide +kernel

/-- **A failing path with an equality in it**, beside the two that the equality refuses. No path of a search has these two. -/
theorem behind_paths : textFailures behindS = [[is 1 false, eqs 0 1], [is 1 true, is 0 false], [is 1 false, is 0 true]] ∧
    books behindS = (4, 1, 0, 3) ∧ textFailures refusedS = [[is 1 true, is 0 false], [is 1 false, is 0 true]] ∧
    books refusedS = (4, 1, 1, 2) ∧
    ((round ((lateRefined refused_follows).run 1 Supply.root) 60).1.failed) = [] := by decide +kernel

/-! ## Draws in branches -/

/-- **With the generator's labels.** The books are closed for `every` of step REP124 too, which draws in both branches. -/
theorem every_books : books everyS = (128, 44, 24, 60) ∧ (textFailures everyS).length = 6 := by decide +kernel

/-! ## A large world -/

/-- **Two paths for 3 * 2 ^ 26 of 2 ^ 28 assignments.** In step REP123 each path of this query had a proof by hand. -/
theorem wide_paths : textFailures wideS = [[is 0 false], [is 1 false, is 0 true]] ∧
    mass (lateWorldOf wideS) (textFailures wideS) = 3 * 2 ^ 26 ∧ size (lateWorldOf wideS) [] = 2 ^ 28 := by decide +kernel

/-- **So the counts are exact at two fuels**, the first with two cut matches. -/
theorem wide_rows : [0, 1].map (fun n => Said.of (textInterval wide_follows rfl n 60)) =
    [⟨(2 ^ 25, 2 ^ 25), (2 ^ 25, 2 ^ 25), true⟩, ⟨(2 ^ 25, 2 ^ 25), (2 ^ 25, 2 ^ 25), true⟩] := by decide +kernel

/-! ## Where disjointness is needed -/

/-- **The plain sum of paths that overlap is wrong**: `c` is `false`, and `d` is `false`, in the world of `hopeless`. They aren't
disjoint, so `mass_apart` doesn't speak of them. The list from the text is disjoint, by `text_apart`. -/
theorem sum_needs_apart : let W := lateWorldOf hopelessS; let L := [[is 0 false], [is 1 false]]
    ¬ Apart W L ∧ mass W L = 8 ∧ cover W [] L = 6 ∧ Apart W (textFailures hopelessS) := by decide +kernel

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP133.walk_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms walk_right
/-- info: 'Cleap.REP133.failures_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms failures_iff
/-- info: 'Cleap.REP133.mass_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms mass_apart
/-- info: 'Cleap.REP133.text_full' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms text_full
/-- info: 'Cleap.REP133.text_books' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms text_books
/-- info: 'Cleap.REP133.text_high' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms text_high
/-- info: 'Cleap.Tests.REP133Client.wide_rows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms wide_rows

end Cleap.Tests.REP133Client
