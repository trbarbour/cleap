import Cleap.Bridge.REP179Chosen
import Cleap.Tests.REP168Client

/-!
# Cleap.Tests.REP179Client: one search that chooses a number from a list, and what it counts (step REP179)

doc/TASK-LEAN-AFTER-1440.md, "REP179"; `Cleap/Bridge/REP179Chosen.lean`; doc/reports/REPORT-REP179.md. The texts and the calls are
those of step REP168's tests.

1. The counts of one search against the sums over the list: zero, paths with fewer draws, failures.
2. Fuel and budget, and a cut apart from a failure.
3. **Repeated numbers**: choices and distinct valuations.
4. **Padding**: every path with as many draws as the longest one.
5. A value outside the list.
-/

namespace Cleap.Tests.REP179Client

open Cleap.REP157 Cleap.REP168 Cleap.REP179
open Cleap.Tests.REP168Client (gate step two shared domain gateF stepF plain)
open Cleap.REP41 (Val all)
open Cleap.REP51 (record bitTy choiceTy)
open KicsLean (Supply)

/-! ## One search for the list -/

/-- What the search itself reports: `true`, `false`, and whether something was cut. -/
def found (a : Ask 1) (ds : List Nat) (n budget : Nat) : Nat × Nat × Bool :=
  let c := REP69.count (a.one ds) REP31.bit (a.pick ds).run n budget
  (c.low true, c.low false, c.reply.flags.narrowingCut)

/-- The assignments of the one world, and those that fail. -/
def sizes (a : Ask 1) (ds : List Nat) : Nat × Nat := ((all (record (a.one ds))).length, (a.pickDead ds).mass)

/-- **The draws that each number makes.** So the paths of the one world differ in length. -/
theorem lengths : domain.map (fun d => (gate.draws d).length) = [0, 1, 2, 3] ∧
    [0, 1, 2].map (fun d => (step.draws d).length) = [1, 3, 5] ∧ [0, 1, 2].map (fun d => (two.draws d).length) = [1, 2, 4] := by decide +kernel

/-- **One search counts the whole list**: 0 alone, where nothing is drawn, 0 to 3, and an empty list. The numbers of assignments
are 1, 1 + 2 + 4 + 8, 2 + 8 + 32, 2 + 4 + 16 and 0. Nothing is cut at fuel 1. -/
theorem counts :
    (found gate [0] 1 400, sizes gate [0]) = ((1, 0, false), (1, 0)) ∧
    (found gate domain 1 400, sizes gate domain) = ((4, 0, false), (15, 11)) ∧
    (found step [0, 1, 2] 1 400, sizes step [0, 1, 2]) = ((25, 17, false), (42, 0)) ∧
    (found two [0, 1, 2] 1 400, sizes two [0, 1, 2]) = ((3, 3, false), (22, 16)) ∧
    (found gate [] 1 400, sizes gate []) = ((0, 0, false), (0, 0)) := by decide +kernel

/-- **They are the sums of plain functions** of the draws, which know nothing of the texts. -/
theorem counts_plain :
    (gate.total domain true, gate.total domain false, (gate.pickDead domain).mass) =
      domain.foldl (fun r d => let t := plain d gateF; (r.1 + t.1, r.2.1 + t.2.1, r.2.2 + t.2.2)) (0, 0, 0) ∧
    (step.total [0, 1, 2] true, step.total [0, 1, 2] false, (step.pickDead [0, 1, 2]).mass) =
      [0, 1, 2].foldl (fun r d => let t := plain (2 * d + 1) fun | b :: l => stepF d b l | [] => none
        (r.1 + t.1, r.2.1 + t.2.1, r.2.2 + t.2.2)) (0, 0, 0) := by decide +kernel

/-- REP168's program with an unknown number, at a fuel that is enough, counts the same. -/
theorem counts_unknown : Cleap.Tests.REP168Client.tallies gate (gate.ask (.hole (.prog [0]))) domain 4 =
    (gate.total domain true, gate.total domain false, (gate.pickDead domain).mass, 0) := by decide +kernel

/-! ## Fuel, budget, cuts and failures -/

/-- The bounds for `true` and for `false`. -/
def shown (a : Ask 1) (ds : List Nat) (n budget : Nat) : (Nat × Nat) × (Nat × Nat) :=
  let i := a.pickInterval ds n budget
  ((i.low true, i.high true), (i.low false, i.high false))

/-- **The budget narrows the interval** around the whole list, for the same fuel. -/
theorem budgets : [0, 20, 40, 60].map (shown step [0, 1, 2] 1) =
      [((0, 42), (0, 42)), ((11, 37), (5, 31)), ((23, 25), (17, 19)), ((25, 25), (17, 17))] ∧
    [0, 3, 10, 14, 20].map (shown gate domain 1) =
      [((0, 4), (0, 4)), ((1, 4), (0, 3)), ((2, 4), (0, 2)), ((3, 4), (0, 1)), ((4, 4), (0, 0))] := by decide +kernel

/-- **A cut isn't a failure.** At fuel 0 the number 0 has its value, and the 4 assignments for the number 2 are cut. At fuel 1 one
of them is `true` and 3 fail. -/
theorem cuts : [0, 1, 2].map (found gate [2, 0] · 400) = [(1, 0, true), (2, 0, false), (2, 0, false)] ∧
    [0, 1, 2].map (fun n =>
      let l := (all (record (gate.one [2, 0]))).map (REP107.meaning (gate.pick [2, 0]) n)
      (l.count .cut, l.count .fail)) = [(4, 0), (0, 3), (0, 3)] ∧ (gate.pickDead [2, 0]).mass = 3 := by decide +kernel

/-! ## Repeated numbers -/

/-- **A repeated number is a choice more, and no new valuation.** -/
theorem repeated : (found gate [1, 1, 2] 1 400, gate.distinct [1, 1, 2] true) = ((3, 0, false), 2) ∧
    (found step [1, 0, 1] 1 400, step.distinct [1, 0, 1] true, step.distinct [1, 0, 1] false) = ((9, 9, false), 5, 5) := by
  decide +kernel

/-- **The tags show it**: 3 assignments give `true`, with 2 tags. -/
theorem tags : let l := ((all (gate.alts [1, 1, 2])).filter fun v => decide (gate.chosen v = some true)).map gate.tag
    (l.length, l.eraseDups.length) = (3, 2) := by decide +kernel

/-- So `tag_inj` fails without its premise. -/
theorem tag_not_inj : ¬ ∀ v w : Val (gate.alts [1, 1]), gate.tag v = gate.tag w → v = w := by
  intro h
  let x : REP107.Point (gate.world 1) := .pair (.con (.here .unit)) .unit
  exact nomatch h (.here x) (.there (.here x)) rfl

/-! ## Padding -/

/-- The draws of all numbers of the list. -/
def every (a : Ask 1) (ds : List Nat) : List Supply := (ds.flatMap a.draws).eraseDups

/-- The naive world: the number is a constructor without fields, and each number has the draws of all. -/
def padded (a : Ask 1) (ds : List Nat) : REP51.World := ([9], choiceTy (ds.map fun _ => 0)) :: (every a ds).map (·, bitTy)

/-- The program there, with the draws at their own places. -/
def naive (a : Ask 1) (ds : List Nat) : KicsLean.Program Bit := fun n _ =>
  .choice (.prog [9]) (ds.map fun _ => 0) fun k => match KicsLean.nth ds k with
    | some d => a.ask (num d) n Supply.root
    | none => .fail

/-- What the search reports there. -/
def foundNaive (a : Ask 1) (ds : List Nat) (n budget : Nat) : Nat × Nat × Bool :=
  let c := REP69.count (padded a ds) REP31.bit (naive a ds) n budget
  (c.low true, c.low false, c.reply.flags.narrowingCut)

/-- Each count times `2 ^ k`, for the `k` draws of the others. -/
def multiplied (a : Ask 1) (ds : List Nat) (v : Bool) : Nat :=
  (ds.map fun d => a.ways d v * 2 ^ ((every a ds).length - (a.draws d).length)).sum

/-- **The overcount.** For `gate` 15 solutions instead of 4, and for `step` 52 and 44 instead of 25 and 17. The search is right
about its world, which is the wrong one. For `shared` each number has one draw, but at a place of its own, and that is enough. -/
theorem overcounts :
    foundNaive gate domain 1 400 = (15, 0, false) ∧ foundNaive step [0, 1, 2] 1 400 = (52, 44, false) ∧
    foundNaive two [0, 1, 2] 1 400 = (104, 104, false) ∧ foundNaive shared [0, 1, 2] 1 400 = (12, 4, false) ∧
    found shared [0, 1, 2] 1 400 = (3, 1, false) ∧
    [(gate, domain), (step, [0, 1, 2]), (two, [0, 1, 2]), (shared, [0, 1, 2])].map
      (fun (a, ds) => (multiplied a ds true, multiplied a ds false)) = [(15, 0), (52, 44), (104, 104), (12, 4)] := by decide +kernel

/-! ## Outside the list -/

/-- **A value outside the list isn't an assignment of the world.** Under a valuation with a fifth constructor and four bits `true`
the program for the list fails at every fuel, although the text gives `true` for the number 4. So a count says nothing of it. -/
theorem outside : (∀ n, KicsLean.Bool.L.sem (REP37.val fun _ => .app 4 (List.replicate 4 (.app 1 [])))
      ((gate.pick domain).run n Supply.root) = .fail) ∧
    gate.total domain true = 4 ∧ gate.total [0, 1, 2, 3, 4] true = 5 := ⟨fun _ => rfl, by decide +kernel⟩

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.REP168.Ask.pick_setting' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ask.pick_setting
/-- info: 'Cleap.REP168.Ask.pick_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ask.pick_same
/-- info: 'Cleap.REP168.Ask.pick_cut_free' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ask.pick_cut_free
/-- info: 'Cleap.REP168.Ask.counts_add' depends on axioms: [propext] -/
#guard_msgs in #print axioms Ask.counts_add
/-- info: 'Cleap.REP168.Ask.total_repeated' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Ask.total_repeated
/-- info: 'Cleap.REP168.Ask.tag_inj' depends on axioms: [propext] -/
#guard_msgs in #print axioms Ask.tag_inj
/-- info: 'Cleap.REP179.padded_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms padded_count
/-- info: 'Cleap.Tests.REP179Client.counts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms counts
/-- info: 'Cleap.Tests.REP179Client.overcounts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms overcounts
/-- info: 'Cleap.Tests.REP179Client.outside' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms outside

end Cleap.Tests.REP179Client
