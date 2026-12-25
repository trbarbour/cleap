import Cleap.Bridge.REP25Search
import Cleap.Tests.REP19Label
import Cleap.Tests.REP13Rename

/-!
# Cleap.Tests.REP25Rename: hidden names exchanged, and the label read again (step REP25)

The controls of doc/TASK-LEAN-AFTER-554.md, "REP25", on the leaf check and the search as they are. The radius is 1. `p 0` is visible,
`p 2` is private, and `σ23` exchanges `p 2` with `p 3`.
-/

namespace Cleap.Tests.REP25Rename

open KicsLean KicsLean.Linear KicsLean.DecisionMap
open Cleap.REP10 Cleap.REP13 Cleap.REP19 Cleap.REP25
open Cleap.Tests.REP4Map (p)
open Cleap.Tests.REP13Rename (σ23 σ24)
open Cleap.Tests.REP19Label (nums at' le ge one guards valid run)

/-! ## A private swap, with a visible name held fixed -/

/-- The private `x` with `2x = 2`, and the visible `y ≤ 1`. The private name comes first in the log. -/
def hidden (n : Nat) : Branch := ⟨[], [(p 7, one n), (p 8, le 0 1)]⟩
theorem swapped : renB σ23 (hidden 2) = hidden 3 ∧ σ23.Fixes [0] ∧ hidden 2 ≠ hidden 3 :=
  ⟨rfl, by decide, fun h => absurd (congrArg (fun b : Branch => b.log.cols) h) (by decide)⟩

/-- **The store is the same list of atoms**, over the columns `p 2, p 0` and `p 3, p 0`. -/
theorem same_store : (hidden 2).clog.cols = [p 2, p 0] ∧ (hidden 3).clog.cols = [p 3, p 0] ∧
    store nums (hidden 2) = store nums (hidden 3) ∧
    store nums (hidden 2) = some [nonneg 0, nonneg 1, .eq ⟨[2], -2⟩, .le ⟨[0, 1], -1⟩] := by decide

/-- **At every credit the labels are equal**: also at the credits too small to find the point. -/
theorem every_credit (r f : Nat) : label nums r f (hidden 3) = label nums r f (hidden 2) := by
  rw [← swapped.1]; exact label_ren nums r f (hidden 2)
/-- The first point comes with 7 calls on both sides, and not with 6. -/
theorem first_point : label nums 1 6 (hidden 2) = some .unresolved ∧ label nums 1 6 (hidden 3) = some .unresolved ∧
    label nums 1 7 (hidden 2) = some (.witnessed [1, 0]) ∧ label nums 1 7 (hidden 3) = some (.witnessed [1, 0]) := by decide +kernel
/-- The visible `y` reads 0 in both, and the value 1 has gone from `p 2` to `p 3`. -/
theorem visible_value : read (hidden 2).log [1, 0] (p 0) = 0 ∧ read (hidden 3).log [1, 0] (p 0) = 0 ∧
    read (hidden 2).log [1, 0] (p 2) = 1 ∧ read (hidden 3).log [1, 0] (p 3) = 1 := by decide

/-! ## With decisions: a successor, an alias and a zero -/

/-- `z = c + 1` for the private `z`, `c` is the visible `y`, and `z ≤ k`. -/
def decided (n : Nat) (k : Int) : Branch := ⟨[(p n, .ctor 1 1), (.arg 0 (p n), .alias (p 0))], [(p 8, le n k)]⟩
theorem decided_swapped (k : Int) : renB σ23 (decided 2 k) = decided 3 k := rfl
theorem decided_store : store nums (decided 2 1) = store nums (decided 3 1) ∧
    interned (decided 2 1).map (decided 2 1).clog.cols = [p 2, .arg 0 (p 2), p 0] ∧
    interned (decided 3 1).map (decided 3 1).clog.cols = [p 3, .arg 0 (p 3), p 0] := by decide
/-- Dropped, witnessed and unresolved each occur on both sides. -/
theorem three_labels : label nums 1 1 (decided 2 (-1)) = none ∧ label nums 1 1 (decided 3 (-1)) = none ∧
    label nums 1 1 (decided 2 1) = some .unresolved ∧ label nums 1 1 (decided 3 1) = some .unresolved ∧
    label nums 1 17 (decided 2 1) = some (.witnessed [1, 0, 0]) ∧
    label nums 1 17 (decided 3 1) = some (.witnessed [1, 0, 0]) := by decide +kernel

/-! ## The typing context left behind -/

/-- Only `p 0` and `p 2` are numbers. -/
def narrow : TypingCtx := fun q => if q = [0] ∨ q = [2] then some (.data .nat) else none
/-- **The label is lost**, and at every credit: the store isn't built. With the renamed context it is there again. -/
theorem left_behind (f : Nat) : label narrow 1 7 (hidden 2) = some (.witnessed [1, 0]) ∧ label narrow 1 f (hidden 3) = some .unresolved ∧
    label (renS σ23 narrow) 1 7 (hidden 3) = some (.witnessed [1, 0]) :=
  ⟨by decide +kernel, untyped_unresolved (x := p 3) (by decide) (by decide) (by decide), by decide +kernel⟩
/-- A dropped branch isn't dropped then. -/
theorem drop_lost : label narrow 1 1 ⟨[], [(p 7, le 2 (-1))]⟩ = none ∧ label narrow 1 1 ⟨[], [(p 7, le 3 (-1))]⟩ = some .unresolved ∧
    label (renS σ23 narrow) 1 1 ⟨[], [(p 7, le 3 (-1))]⟩ = none := by decide +kernel
/-- **The search reaches it.** The program with the new name is refused in the old context, and accepted in the renamed one. -/
def see (S : TypingCtx) (f : Nat) (t : N.L) : List BLabel × Nat × Bool :=
  let r := searchB S (refSolverC intervalCloser 1) f t 20
  (r.candidates.map (·.label), r.refused.length, r.exhaustive)
theorem search_context : see narrow 7 (guards (hidden 2).log) = ([.witnessed [0, 1]], 0, true) ∧
    see narrow 7 (guards (hidden 3).log) = ([], 1, false) ∧
    see (renS σ23 narrow) 7 (guards (hidden 3).log) = ([.witnessed [0, 1]], 0, true) := by decide +kernel

/-! ## A program that makes a private name -/

/-- The program chooses, and its second alternative asks about the private unknown `n`. -/
def program (n : Nat) : N.L := .choice (p 0) [0, 1] fun | 0 => .zero | _ => guards [(p 7, one n), (p 8, le 1 1)]
theorem program_swapped : renT σ23 (program 2) = program 3 := by
  simp only [renT, program]
  congr 1
  funext k
  split <;> rfl
/-- **Every solver, credit and budget**, by the general theorem. -/
theorem program_same (s : List Atom → Verdict) (f n : Nat) :
    (searchB nums s f (program 3) n).candidates.map (·.label) = (searchB nums s f (program 2) n).candidates.map (·.label) ∧
    (searchB nums s f (program 3) n).exhaustive = (searchB nums s f (program 2) n).exhaustive := by
  have := searchB_seen (ρ := σ23) nums s f (program 2) n
  rw [program_swapped] at this
  exact ⟨this.1, this.2.2.2⟩
theorem program_labels : run 5 (program 2) = ([.witnessed [], .witnessed [0, 1]], true) ∧ run 5 (program 3) = run 5 (program 2) ∧
    run 4 (program 2) = ([.witnessed [], .unresolved], false) ∧ run 4 (program 3) = run 4 (program 2) := by decide +kernel

/-! ## Two waiting branches, each with a renaming of its own -/

/-- The client asks about `p 0` only, and each branch has already logged something about its private `p 2`. -/
def asks : N.L := .guard (p 8) (.atom (le 0 1)) .zero
def waiting (n : Nat) : Branch := ⟨[], [(p 7, one n)]⟩
theorem own (s : List Atom → Verdict) (k f : Nat) :
    (bbfs nums asks k [waiting 3, waiting 4] [] ⟨[], Flags.none, [], 0⟩).answers.map (fun x => leafLabel nums s f x.branch) =
      (bbfs nums asks k [waiting 2, waiting 2] [] ⟨[], Flags.none, [], 0⟩).answers.map fun x => leafLabel nums s f x.branch := by
  have fixes : ∀ ρ : Renaming, ρ.Fixes [8] → ρ.Fixes [0] → AllT ρ.Fixes asks := fun ρ a b =>
    ⟨a, fun x m => by cases List.mem_singleton.mp m; exact b, trivial⟩
  exact labels_moved nums (round_moved nums asks k
    (.cons ⟨σ23, fixes _ (by decide) (by decide), rfl, (rfl : waiting 3 = renB σ23 (waiting 2))⟩ (.cons ⟨σ24, fixes _ (by decide) (by decide), rfl,
      (rfl : waiting 4 = renB σ24 (waiting 2))⟩ .nil)) .nil
    (r := ⟨[], Flags.none, [], 0⟩) (s := ⟨[], Flags.none, [], 0⟩) ⟨.nil, rfl, rfl, rfl⟩) s f

/-! ## Another order of columns -/

/-- The other private name, and the guards in the other order. -/
def turned : Branch := ⟨[], (hidden 3).log.reverse⟩
theorem turned_upTo : AtomsUpTo σ23 (hidden 2) turned := by
  unfold AtomsUpTo
  rw [swapped.1]
  exact .of_perm [] (List.reverse_perm (hidden 3).log).symm
/-- **The order makes the difference, not the name.** The table is `p 0, p 3` where the renaming alone gives `p 3, p 0`, and the first
point comes with 5 calls instead of 7. -/
theorem other_order : turned.clog.cols = [p 0, p 3] ∧ (renB σ23 (hidden 2)).clog.cols = [p 3, p 0] ∧
    label nums 1 5 turned = some (.witnessed [0, 1]) ∧ label nums 1 5 (hidden 2) = some .unresolved ∧
    label nums 1 5 (hidden 3) = some .unresolved := by decide +kernel
/-- Dropping can't differ, at any credit, and the point is there from 50 on. -/
theorem other_order_settles (r f : Nat) : (label nums r f (hidden 2) = none ↔ label nums r f turned = none) ∧
    (50 ≤ f → Witnessed nums 1 f turned) :=
  ⟨atoms_dropped turned_upTo nums r f, fun h => atoms_found (S := nums) turned_upTo (f := 7)
    ((show enough (renS σ23 nums) 1 turned = 50 by decide +kernel) ▸ h) ⟨_, first_point.2.2.1⟩⟩
/-- **Reachable**: two programs that differ in the hidden name and in the order of their guards, at one credit. (The search puts a new
atom in front, so the logs are the programs' guards in reverse.) -/
theorem search_order : run 5 (guards (hidden 2).log) = ([.witnessed [0, 1]], true) ∧
    run 5 (guards turned.log) = ([.unresolved], false) ∧ run 5 (guards (hidden 3).log) = ([.witnessed [0, 1]], true) := by
  decide +kernel

/-! ## What isn't a renaming -/

/-- **Two names made one.** `x ≤ 0` and `z ≥ 1` have a point, and with one name for both the branch is dropped. No `Renaming` does
this, since it has an inverse. -/
def pair (a b : Nat) : Branch := ⟨[], [(p 7, le a 0), (p 8, ge b 1)]⟩
theorem merged : (∃ m, label nums 1 9 (pair 2 3) = some (.witnessed m)) ∧ label nums 1 9 (pair 2 2) = none ∧
    ∀ ρ : Renaming, renB ρ (pair 2 3) ≠ pair 2 2 := by
  refine ⟨⟨[0, 1], by decide +kernel⟩, by decide +kernel, fun ρ h => ?_⟩
  have h := congrArg (fun b : Branch => b.clog.cols) h
  simp only [clog_ren, cols_ren] at h
  have := congrArg List.length h
  simp only [List.length_map] at this
  exact absurd this (by decide)
/-- **A new name that is already in use**: `p 0` is visible and logged. Writing it for the private name merges the two, while the
swap moves the visible name away and keeps the label. -/
theorem capture : label nums 1 9 (pair 2 0) = some (.witnessed [0, 1]) ∧ label nums 1 9 (pair 0 0) = none ∧
    renB (swap [0] [2]) (pair 2 0) = pair 0 2 ∧ label nums 1 9 (pair 0 2) = some (.witnessed [0, 1]) ∧ ¬ (swap [0] [2]).Fixes [0] :=
  ⟨by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide⟩

/-! ## Axioms -/

/-- info: 'Cleap.REP25.exactStore_ren' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP25.exactStore_ren
/-- info: 'Cleap.REP25.leafLabel_ren' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP25.leafLabel_ren
/-- info: 'Cleap.REP25.untyped_unresolved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP25.untyped_unresolved
/-- info: 'Cleap.REP25.label_context' does not depend on any axioms -/
#guard_msgs in #print axioms Cleap.REP25.label_context
/-- info: 'Cleap.REP25.upTo_found' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP25.upTo_found
/-- info: 'Cleap.REP25.upTo_replay' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP25.upTo_replay
/-- info: 'Cleap.REP25.atoms_dropped' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP25.atoms_dropped
/-- info: 'Cleap.REP25.searchB_ren' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP25.searchB_ren
/-- info: 'Cleap.REP25.round_moved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP25.round_moved
/-- info: 'Cleap.REP25.labels_moved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP25.labels_moved
/-- info: 'Cleap.Tests.REP25Rename.other_order_settles' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.REP25Rename.other_order_settles

end Cleap.Tests.REP25Rename
