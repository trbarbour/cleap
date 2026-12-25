import Cleap.Bridge.REP22Search
import Cleap.Tests.REP19Label

/-!
# Cleap.Tests.REP22Alias: one equation, written both ways (step REP22)

The controls of doc/TASK-LEAN-AFTER-526.md, "REP22", on the leaf check and the search as they are. As in
`Cleap.Tests.REP19Label` the radius is 1, `p n` is the unknown with the path `[n]`, and every unknown is a number.
-/

namespace Cleap.Tests.REP22Alias

open KicsLean KicsLean.Linear KicsLean.DecisionMap
open Cleap.REP10 (SameBranch)
open Cleap.REP19 Cleap.REP22
open Cleap.Tests.REP4Map (p SameModels)
open Cleap.Tests.REP19Label

/-- Twins, by computation. -/
theorem twin {D E : DecisionMap} (l : D.wellScoped = true) (r : E.wellScoped = true) (a : Known D E) (b : Known E D) : Twin D E :=
  ⟨wellScoped_sound l, wellScoped_sound r, a, b⟩

/-! ## The stores of one equation -/

/-- `x = y` and `y = x`. -/
def xy : DecisionMap := [(p 0, .alias (p 1))]
def yx : DecisionMap := [(p 1, .alias (p 0))]
/-- `2x - y ≤ -1`: impossible if `x = y`, and only then visible to the solver. -/
def both : AtomLog := [(p 8, tie (p 0) (p 1))]
theorem xy_yx : Twin xy yx := twin (by decide) (by decide) (by decide) (by decide)

/-- **The exact stores are equal**: one column, for `y` or for `x`, and the row `x ≤ -1`. The alias itself leaves no row, since the log
mentions the representative only. -/
theorem stores : (⟨xy, both⟩ : Branch).clog.cols = [p 1] ∧ (⟨yx, both⟩ : Branch).clog.cols = [p 0] ∧
    store nums ⟨xy, both⟩ = some [nonneg 0, .le ⟨[1], 1⟩] ∧ store nums ⟨yx, both⟩ = some [nonneg 0, .le ⟨[1], 1⟩] := by decide
theorem dropped_both (f : Nat) : at' (f + 1) xy both = none ∧ at' (f + 1) yx both = none :=
  have d : at' (f + 1) xy both = none :=
    (separates (E := []) (valid (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) 1 f).1
  ⟨d, (dropped_twin (b := ⟨xy, both⟩) (c := ⟨yx, both⟩) (valid (by decide) (by decide) (by decide) (by decide))
    (valid (by decide) (by decide) (by decide) (by decide)) xy_yx (fun _ => .rfl) 1 (f + 1)).mp d⟩
/-- Without the equation the same log is never dropped. -/
example (f : Nat) : at' f [] both ≠ none :=
  (separates (D := xy) (valid (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) 1 f).2

/-! ## A direction that adds a column -/

/-- REP19's example: `x = c + 1`, and `c` and `y` are one number. Only `toward` leads from `x` to `y`. -/
theorem toward_away : Twin toward away := twin (by decide) (by decide) (by decide) (by decide)
/-- **The stores differ**, by a column and by the row of the alias, `c - y = 0`. -/
theorem extra_column :
    store nums ⟨away, [(p 8, le 0 1)]⟩ = some [nonneg 0, .eq ⟨[1, -1], -1⟩, nonneg 1, .le ⟨[1], -1⟩] ∧
    store nums ⟨toward, [(p 8, le 0 1)]⟩ =
      some [nonneg 0, .eq ⟨[1, -1], -1⟩, nonneg 1, .eq ⟨[0, 1, -1], 0⟩, nonneg 2, .le ⟨[1], -1⟩] := by decide
/-- **So the credit for the first point differs, 8 against 17**, and in between one branch is witnessed and the other unresolved. -/
theorem credit : at' 8 away [(p 8, le 0 1)] = some (.witnessed [1, 0]) ∧ at' 8 toward [(p 8, le 0 1)] = some .unresolved ∧
    at' 17 toward [(p 8, le 0 1)] = some (.witnessed [1, 0, 0]) := ⟨direction.2.1, by decide +kernel, direction.2.2.2⟩
/-- **Dropping doesn't differ**, at any credit. -/
theorem kept_both (f : Nat) : at' f away [(p 8, le 0 1)] ≠ none ∧ at' f toward [(p 8, le 0 1)] ≠ none :=
  ⟨kept (b := ⟨away, [(p 8, le 0 1)]⟩) (by decide +kernel) f, kept (b := ⟨toward, [(p 8, le 0 1)]⟩) (by decide +kernel) f⟩
/-- With the atom `y ≤ -1` both are dropped, though `y` is a representative in one and not in the other. -/
theorem dropped_below : at' 1 toward [(p 8, le 1 (-1))] = none ∧ at' 1 away [(p 8, le 1 (-1))] = none := by decide +kernel

/-! ## Two decided unknowns: the equation goes to their arguments -/

/-- `x` and `y` are successors before they are joined. The join is recorded one place down, one way or the other. -/
def merged : Option DecisionMap := addBinds [] [(p 0, .ctor 1 1), (p 1, .ctor 1 1), (p 0, .alias (p 1))]
def merged' : Option DecisionMap := addBinds [] [(p 0, .ctor 1 1), (p 1, .ctor 1 1), (p 1, .alias (p 0))]
def up : DecisionMap := [(.arg 0 (p 0), .alias (.arg 0 (p 1))), (p 1, .ctor 1 1), (p 0, .ctor 1 1)]
def down : DecisionMap := [(.arg 0 (p 1), .alias (.arg 0 (p 0))), (p 1, .ctor 1 1), (p 0, .ctor 1 1)]
theorem merge : merged = some up ∧ merged' = some down ∧ Twin up down :=
  ⟨by decide, by decide, twin (by decide) (by decide) (by decide) (by decide)⟩
/-- Here `x` and `y` stay two columns on both sides, so the solver doesn't see the contradiction on either. -/
example : at' 9 up both = some .unresolved ∧ at' 9 down both = some .unresolved := by decide +kernel

/-! ## Positive controls: changes that aren't only a direction -/

/-- **Twins are more than equal models.** REP19's pair has the same models: `x` is an alias of `y`, and `y` is zero, or both are zero on
their own. The first records all that the second does, but not conversely. -/
theorem not_twins : SameBranch ⟨linked, three⟩ ⟨apart, three⟩ ∧ Known apart linked ∧ ¬ Known linked apart :=
  ⟨linked_apart, by decide, by decide⟩

/-- **The order of the guards does matter.** The same three bindings, `x = y`, `x = 0` and `y = 0`: joined first, or decided first. -/
def joinFirst : Binds := [(p 0, .alias (p 1)), (p 0, zero), (p 1, zero)]
def zeroFirst : Binds := [(p 0, zero), (p 1, zero), (p 0, .alias (p 1))]
def joinedMap : DecisionMap := [(p 1, zero), (p 0, .alias (p 1))]
def zerosMap : DecisionMap := [(p 1, zero), (p 0, zero)]
theorem reordered : joinFirst.Perm zeroFirst ∧ addBinds [] joinFirst = some joinedMap ∧ addBinds [] zeroFirst = some zerosMap :=
  ⟨(List.Perm.swap ..).trans (.cons _ (.swap ..)), by decide, by decide⟩
/-- One is dropped by the first call, and the other at **no** credit. -/
theorem order_drops (f : Nat) : at' (f + 1) joinedMap both = none ∧ at' f zerosMap both ≠ none :=
  separates (valid (by decide) (by decide) (by decide) (by decide)) (by decide) (by decide) 1 f
/-- The search does the same: one candidate more. -/
theorem order_search : run 9 (bound joinFirst both) = ([], true) ∧ run 9 (bound zeroFirst both) = ([.unresolved], false) := by
  decide +kernel
/-- Turning the equation, with the order kept, never does. -/
theorem turned_search :
    run 9 (bound [(p 1, .alias (p 0)), (p 0, zero), (p 1, zero)] both) = ([], true) ∧
    run 9 (bound [(p 0, zero), (p 1, zero), (p 1, .alias (p 0))] both) = ([.unresolved], false) := by decide +kernel

/-! ## A program, by the general theorem -/

/-- `x = c + 1` and `c = y`, one way or the other, and then `x ≤ 1`. -/
def ask (l : Binds) : N.L := .guard (p 6) (.bind l) (guards [(p 8, le 0 1)])
def one' : Binds := [(p 0, .ctor 1 1), (c, .alias (p 1))]
def other : Binds := [(p 0, .ctor 1 1), (p 1, .alias c)]
theorem ask_turned : TurnedTerm (ask one') (ask other) := .bind _ (.cons (.same _) (.cons (.flip _ _) .nil)) (.atom _ _ .zero)
theorem ask_good : N.L.Good [] (ask one') := by
  refine .guard ⟨?_, fun _ e D w _ => ?_⟩ (.guard ⟨trivial, fun _ e => nomatch e⟩ .zero)
  · exact ⟨trivial, fun _ e => (nomatch e), ⟨trivial, 1, List.mem_cons_self, by decide⟩, fun _ e => by cases e; trivial, trivial⟩
  · cases e
    refine ⟨⟨trivial, fun _ e => nomatch e⟩, fun D' h => ?_⟩
    obtain ⟨_, _, d, _⟩ := ctor_of w (i := p 0) trivial h
    exact ⟨⟨⟨trivial, .inl ⟨1, 1, d, by decide⟩⟩, fun _ e => by cases e; trivial⟩, fun _ _ => trivial⟩
theorem ask_typed : N.L.Typed nums (ask one') := by
  refine .guard (fun b m => ?_) (.guard trivial .zero)
  rcases List.mem_cons.mp m with rfl | m
  · exact ⟨[.nat], rfl, rfl⟩
  · cases List.mem_singleton.mp m; exact ⟨.nat, rfl, rfl⟩
/-- **Every radius, credit and budget**: as many candidates. -/
theorem ask_same (r f n : Nat) : (searchB nums (refSolverC intervalCloser r) f (ask one') n).candidates.length =
    (searchB nums (refSolverC intervalCloser r) f (ask other) n).candidates.length :=
  candidates_turned ask_turned ask_good ask_typed r f n
/-- **What still differs is the label**, and with it whether the round calls itself exhaustive. -/
theorem ask_label : run 8 (ask one') = ([.unresolved], false) ∧ run 8 (ask other) = ([.witnessed [1, 0]], true) := by decide +kernel

/-! ## Outside the premises -/

/-- A cycle of aliases isn't a well-scoped map, so it has no twin. -/
example (E : DecisionMap) : ¬ Twin loop E := fun h => by
  obtain ⟨r, a, _⟩ := h.left.acyclic
  have x := a (p 0) (p 1) (by decide)
  have y := a (p 1) (p 0) (by decide)
  omega

/-! ## Axioms -/

/-- info: 'Cleap.REP22.Known.sat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP22.Known.sat
/-- info: 'Cleap.REP22.Twin.turned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP22.Twin.turned
/-- info: 'Cleap.REP22.crossing_known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP22.crossing_known
/-- info: 'Cleap.REP22.dropped_known' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP22.dropped_known
/-- info: 'Cleap.REP22.dropped_extends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP22.dropped_extends
/-- info: 'Cleap.REP22.dropped_twin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP22.dropped_twin
/-- info: 'Cleap.REP22.separates' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP22.separates
/-- info: 'Cleap.REP22.search_turned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP22.search_turned
/-- info: 'Cleap.Tests.REP22Alias.reordered' does not depend on any axioms -/
#guard_msgs in #print axioms Cleap.Tests.REP22Alias.reordered
/-- info: 'Cleap.Tests.REP22Alias.order_drops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.REP22Alias.order_drops
/-- info: 'Cleap.Tests.REP22Alias.ask_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.REP22Alias.ask_same

end Cleap.Tests.REP22Alias
