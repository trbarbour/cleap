import Cleap.Bridge.M162Clash
import Cleap.Bridge.NegFindParts
import Cleap.Tests.M155Lost

/-!
# Cleap.Tests.M162Tests: clients of step M162's theorems, and the smallest case against them (step M162)

doc/TASK-LEAN-AFTER-1258.md M162; doc/reports/REPORT-M162.md.
-/

open Cleap.Bridge
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M23Round (Src Row)
open Cleap.Bridge.M145Equal (wider)
open Cleap.Bridge.M162Found (tried)

namespace Cleap.Tests.M162Tests

open Cleap.Tests.M155Lost (usual answers crowd two crowd_lost)

/-! ## The command's search -/

/-- **For the search of `#logic_neg_find` itself**, with any limits that don't evict: a point that it returns is the only whole corner that it reached. -/
theorem search_tried {n : Nat} {gs : List Con} (hn : ∀ c ∈ gs, c.cs.length = n) (lim : M92Joint.Limits) (he : lim.evict = false) :
    tried n gs lim = match NegFind.search n gs lim with | .yes y => [y] | _ => [] := by
  rw [M162Found.find_tried hn lim he]
  unfold NegFind.search
  rw [M113Look.run_same]
  generalize (M92Joint.run n gs lim).found = f
  cases f with
  | table => rfl
  | sums f => cases f with
    | wide => rfl
    | told f => cases f with
      | short => rfl
      | whole f => cases f with
        | archive => rfl
        | replied r => cases r with
          | excluded => rfl
          | point => rfl
          | stopped w => cases w <;> rfl

/-- The command's limits don't evict. -/
example : NegFind.limits.evict = false := rfl

/-! ## Without the premise

`1 ≤ 3b` and `2b ≤ 4a + 5`, with room for three facts. `a = 0, b = 1` is a solution. With eviction on, a fact that had replaced a guard leaves, and then a whole corner breaks that guard. -/

def pair : List Con := [⟨1, [0, -3], 1⟩, ⟨2, [-4, 2], -5⟩]

def three (evict : Bool) : M92Joint.Limits := { facts := 3, evict, caps := { table := 1024 } }

example : pair.all (·.holds [0, 1]) = true := by decide

/-- **An eviction makes the search pass a whole corner by.** So `evict = false` can't be left out. -/
theorem passed_by : (tried 2 pair (three true)).any (fun y => !pair.all (·.holds y)) = true := by decide +kernel

theorem premise_needed : ¬ ∀ (n : Nat) (gs : List Con) (lim : M92Joint.Limits), (∀ c ∈ gs, c.cs.length = n) → ∀ y ∈ tried n gs lim, gs.all (·.holds y) = true := fun h => by
  obtain ⟨y, hy, no⟩ := List.any_eq_true.mp passed_by
  rw [h 2 pair (three true) (by decide) y hy] at no
  exact Bool.false_ne_true no

/-- The same request without eviction, by the theorem: nothing is passed by. -/
example : tried 2 pair (three false) = M162Found.Found.points (M92Joint.run 2 pair (three false)).found := M162Found.find_tried (by decide) _ rfl

/-! ## Step M155's two losses

In both the longer sums bring facts that take the last places. No whole corner was missed. -/

theorem no_points {n : Nat} {gs : List Con} {f : M92Joint.Found n gs} (h : f.answers = false) : M162Found.Found.points f = [] := by
  cases f with
  | table => rfl
  | sums f => cases f with
    | wide => rfl
    | told f => cases f with
      | short => rfl
      | whole f => cases f with
        | archive => rfl
        | replied r => cases r with
          | point => cases h
          | excluded => cases h
          | stopped => rfl

/-- The lost contradiction: no round reaches a whole corner. -/
theorem crowd_none : tried 4 crowd (wider usual 1024 1024) = [] := by
  rw [M162Found.find_tried (by decide) _ rfl]
  refine no_points ?_
  have := crowd_lost
  unfold answers at this
  rw [M113Look.run_same] at this
  exact this

/-- The lost solution. Today a round reaches one whole corner, the answer. With longer sums none of the corners is whole, although solutions exist. -/
def twoTried : List (List (List Nat)) := [tried 3 two usual, tried 3 two (wider usual 128 1024), tried 3 two (wider usual 1024 1024)]

/-- info: [1, 1, 0] -/
#guard_msgs in #eval twoTried.map List.length
/-- info: true -/
#guard_msgs in #eval twoTried.all fun ys => ys.all fun y => two.all (·.holds y)

/-! ## A contradiction among more facts

`2a + 1 ≤ 2b` and `2b ≤ 2a + 1`, the heart of `crowd`, hold together at `a = 0, b = 1/2`. With the division `a + 1 ≤ b` they don't. So **the division has to get a place, and then no other fact can hide
the contradiction**. -/

def heart : List Con := [⟨1, [2, -2], 1⟩, ⟨2, [-2, 2], -1⟩]

/-- The guards alone reach a corner. -/
theorem heart_reached : (M30Bound.start 2 (M46Allow.initial heart).facts).settle 10 matches (.reached _, _) := by decide +kernel

/-- The first division as a line of evidence, and the facts with it. -/
def divided : M30Bound.State := ⟨[⟨.div 2 (.row 0), ([1, -1], 1)⟩], [(.row 0, ([2, -2], 1)), (.row 1, ([-2, 2], -1)), (.line 0, ([1, -1], 1))], false⟩

theorem divided_told : M97Facts.Told 2 heart divided := ⟨⟨by decide, by decide⟩, fun f hf => by
  cases hf with
  | head => rfl
  | tail _ hf => cases hf with
    | head => rfl
    | tail _ hf => cases hf with
      | head => rfl
      | tail _ hf => cases hf⟩

theorem divided_clash : ∃ u r k, (M30Bound.start 2 divided.facts).settle 10 = (.clash u r, k) := by
  have h : ((M30Bound.start 2 divided.facts).settle 10 matches (.clash _ _, _)) = true := by decide +kernel
  revert h
  generalize (M30Bound.start 2 divided.facts).settle 10 = x
  obtain ⟨c, k⟩ := x
  cases c with
  | clash u r => exact fun _ => ⟨u, r, k, rfl⟩
  | _ => exact fun h => absurd h Bool.false_ne_true

/-- **A client of `clash_kept`**: whatever facts are added, with whatever evidence, no round reaches a corner. -/
theorem stays {st : M30Bound.State} (told : M97Facts.Told 2 heart st) (o : ∀ x ∈ divided.facts, x ∈ st.facts) {fuel k : Nat} {u : M30Bound.Tab} :
    (M30Bound.start 2 st.facts).settle fuel ≠ (.reached u, k) := by
  obtain ⟨_, _, _, e⟩ := divided_clash
  exact M162Clash.clash_kept divided_told told (fun x hx => ⟨x, o x hx, M80Search.implied_self _⟩) e

/-! ## What the proofs rest on -/

/-- info: 'Cleap.Bridge.M162Corner.Fit.point' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms M162Corner.Fit.point
/-- info: 'Cleap.Bridge.M162Found.find_tried' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms M162Found.find_tried
/-- info: 'Cleap.Bridge.M162Clash.clash_kept' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms M162Clash.clash_kept
/-- info: 'Cleap.Tests.M162Tests.premise_needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms premise_needed

end Cleap.Tests.M162Tests
