import Cleap.Bridge.REP13Rename
import Cleap.Tests.REP10Branch

/-!
# Cleap.Tests.REP13Rename: private roots, renamed in part and in full (step REP13)

The controls of doc/TASK-LEAN-PARALLEL-478.md, "REP13", on the search as it is. `p 0` and `p 1` are visible, `p 2` is private to
the first branch, and `σ23` exchanges `p 2` and `p 3`.
-/

namespace Cleap.Tests.REP13Rename

open KicsLean KicsLean.DecisionMap
open Cleap.REP10 Cleap.REP13
open Cleap.Tests.REP4Map (p)
open Cleap.Tests.REP10Branch (yes no never always start none' mine yours)

def σ23 : Renaming := swap [2] [3]
def σ24 : Renaming := swap [2] [4]

/-! ## The swap -/

/-- The argument suffix is kept, a visible root is fixed, and the other private root comes back. -/
example : ren σ23 (.arg 1 (.arg 0 (p 2))) = .arg 1 (.arg 0 (p 3)) ∧ ren σ23 (p 0) = p 0 ∧ ren σ23 (p 3) = p 2 := by decide
/-- Keys, alias targets and references all move. -/
example : renB σ23 ⟨[(p 2, .alias (p 0)), (p 1, .alias (p 2))], [(p 2, ⟨[(p 0, 1), (p 2, -1)], 0, .eq⟩)]⟩ =
    ⟨[(p 3, .alias (p 0)), (p 1, .alias (p 3))], [(p 3, ⟨[(p 0, 1), (p 3, -1)], 0, .eq⟩)]⟩ := rfl
/-- A root made below another by the supply is a root of its own, and the swap doesn't move it. -/
example : ren σ23 (Supply.split [2]).1.id = (Supply.split [2]).1.id := by decide

theorem related (b : Branch) (h : b.map.WellScoped) (n : (b.log.map Prod.fst).Nodup) (ρ : Renaming) : SameUpTo ρ b (renB ρ b) :=
  SameBranch.refl (wellScoped_ren h) (nodup_ren n)

/-! ## The collision of private names -/

theorem mine_yours : SameUpTo σ23 mine yours :=
  related mine (wellScoped_sound (by decide)) (by decide) σ23

/-- A guard that binds the name `p 2`. -/
def takes (n : Nat) : N.L := .guard (p 9) (.bind [(p n, yes)]) .zero
/-- **With the same term on both sides they differ**, as in REP10; -/
theorem collision : kind (N.L.bprobe mine (takes 2)) = .fail ∧ kind (N.L.bprobe yours (takes 2)) = .assume := by decide
/-- **with the renamed term they agree**: both refuse. -/
theorem collision_renamed : renT σ23 (takes 2) = takes 3 ∧ kind (N.L.bprobe yours (takes 3)) = .fail := ⟨rfl, by decide⟩

/-- **A guard key**: one log has `p 2`, and the other has `p 3`. -/
def keyed (n : Nat) : Branch := ⟨[], [(p n, never)]⟩
def asks (n : Nat) : N.L := .guard (p n) (.atom always) .zero
theorem keys : SameUpTo σ23 (keyed 2) (keyed 3) ∧
    kind (N.L.bprobe (keyed 2) (asks 2)) = .clash ∧ kind (N.L.bprobe (keyed 3) (asks 2)) = .post ∧
    renT σ23 (asks 2) = asks 3 ∧ kind (N.L.bprobe (keyed 3) (asks 3)) = .clash :=
  ⟨related (keyed 2) (wellScoped_sound (by decide)) (by decide) σ23, by decide, by decide, rfl, by decide⟩
/-- The refusal that is recorded has the renamed key, and the same reason. -/
example : (bdecide none' (keyed 2) (N.L.bprobe (keyed 2) (asks 2))).2 = some ⟨p 2, .clash⟩ ∧
    (bdecide none' (keyed 3) (N.L.bprobe (keyed 3) (asks 3))).2 = some ⟨p 3, .clash⟩ := by decide

/-! ## A stale term -/

/-- A choice that reads the old root. -/
def reads (n : Nat) : N.L := .choice (p n) [0, 0] fun | 0 => .zero | _ => .succ .zero
/-- **Only the branch was renamed**: a decided choice is asked again. A round then finds two answers for one. -/
theorem stale : kind (N.L.bprobe mine (reads 2)) = .value ∧ kind (N.L.bprobe (renB σ23 mine) (reads 2)) = .need ∧
    (bbfs none' (reads 2) 9 [mine] [] start).answers.length = 1 ∧
    (bbfs none' (reads 2) 9 [renB σ23 mine] [] start).answers.length = 2 := by decide +kernel
theorem reads_good (n : Nat) : N.L.Good [] (reads n) := .choice trivial fun k _ _ => by
  split
  · exact .zero
  · exact .succ .zero
theorem reads_renamed : renT σ23 (reads 2) = reads 3 := by
  simp only [renT, reads]
  congr 1
  funext k
  split <;> rfl
/-- Renamed with the branch, the term has the same round, at every budget. -/
example (k : Nat) : SameResult (renRes (ρ := σ23) (bbfs none' (reads 2) k [mine] [] start))
    (bbfs none' (reads 3) k [yours] [] start) := by
  have := round_upTo none' (reads_good 2) k (.cons mine_yours .nil) .nil (r := start) (s := start) ⟨.nil, rfl, rfl, rfl⟩
  rwa [reads_renamed] at this

/-! ## An alias to a visible root -/

/-- The private root is an alias of the visible `p 0`, and on the other side `p 0` is an alias of the private root. -/
def aliased : Branch := ⟨[(p 2, .alias (p 0))], []⟩
def aliased' : Branch := ⟨[(p 0, .alias (p 3))], []⟩
/-- The renaming and the direction of the alias go together: `SameBranch` does the rest once the names agree. -/
theorem alias_visible : SameUpTo σ23 aliased aliased' :=
  ⟨⟨wellScoped_sound (by decide), wellScoped_sound (by decide), fun σ _ => by
    simp only [Sat, renB, renM, aliased, aliased', List.map_cons, List.map_nil, List.mem_singleton, forall_eq, renE, renD,
      Decision.holds_alias_iff]
    exact eq_comm⟩, by decide, by decide, fun _ => rfl⟩
/-- A client that knows only `p 0` sees the same refusals and choices, with no renaming of the term. -/
example (k : Nat) : HiddenResult none' (reads 0) (bbfs none' (reads 0) k [aliased] [] start)
    (bbfs none' (reads 0) k [aliased'] [] start) :=
  round_hidden none' (reads_good 0) k (.cons ⟨σ23, ⟨by decide, fun j => by dsimp only; split <;> trivial⟩, rfl, alias_visible⟩ .nil) .nil
    ⟨.nil, rfl, rfl, rfl⟩
/-- **A visible root must be fixed.** Exchanging `p 0` and `p 2` renames a branch correctly too, but a client that says `p 0`
now asks about something else. -/
theorem visible_moved : ¬ (swap [0] [2]).Fixes [0] ∧
    kind (N.L.bprobe ⟨[(p 0, no)], []⟩ (takes 0)) = .fail ∧
    kind (N.L.bprobe (renB (swap [0] [2]) ⟨[(p 0, no)], []⟩) (takes 0)) = .assume := by decide

/-! ## A name that is allocated later -/

/-- The choice on `p 0` is all that the first step reads. Its second alternative makes a new unknown from the supply `s`. -/
def later (s : Supply) : N.L := .choice (p 0) [0, 0] fun
  | 0 => .zero
  | _ => .guard (p 9) (.bind [(s.id, yes)]) .zero

/-- **Fresh for the map, the log and everything that has been evaluated isn't enough.** `p 3` occurs nowhere in the first branch, and the
first steps agree: one choice, two children. But the second child allocates `p 3`, and finds it taken. -/
theorem fresh_too_early :
    [3] ∉ mine.map.map (·.1.root) ∧ mine.log = [] ∧
    kind (N.L.bprobe mine (later [3])) = kind (N.L.bprobe yours (later [3])) ∧
    (bchildren none' mine (N.L.bprobe mine (later [3]))).length = (bchildren none' yours (N.L.bprobe yours (later [3]))).length ∧
    (bbfs none' (later [3]) 9 [mine] [] start).answers.length = 2 ∧
    (bbfs none' (later [3]) 9 [yours] [] start).answers.length = 1 := by decide +kernel
/-- The premise that fails is the one about every alternative, -/
theorem later_not_fixed : ¬ AllT σ23.Fixes (later [3]) := fun h => absurd ((h.2 1).2.1 _ List.mem_cons_self).1 (by decide)
/-- and it holds for every supply that is fresh for **both** private roots. -/
theorem later_fixed {s : Supply} (h : s ≠ [2]) (k : s ≠ [4]) : AllT σ24.Fixes (later s) :=
  ⟨by decide, fun j => by
    dsimp only
    split
    · trivial
    · refine ⟨by decide, fun e m => ?_, trivial⟩
      cases List.mem_singleton.mp m
      exact ⟨swap_fixes h k, fun _ e => nomatch e⟩⟩
theorem later_good (s : Supply) : N.L.Good [] (later s) := .choice trivial fun k _ _ => by
  split
  · exact .zero
  · exact .guard ⟨⟨trivial, (fun _ e => nomatch e), trivial⟩,
      fun _ e _ _ _ => by cases e; exact ⟨⟨trivial, fun _ e => nomatch e⟩, fun _ _ => trivial⟩⟩ .zero
/-- So with `p 4` in place of `p 3` the rounds agree, though the term isn't renamed. -/
theorem fresh_for_both (k : Nat) : HiddenResult none' (later [3]) (bbfs none' (later [3]) k [mine] [] start)
    (bbfs none' (later [3]) k [renB σ24 mine] [] start) :=
  round_hidden none' (later_good _) k
    (.cons ⟨σ24, later_fixed (by decide) (by decide), rfl, related mine (wellScoped_sound (by decide)) (by decide) σ24⟩ .nil) .nil
    ⟨.nil, rfl, rfl, rfl⟩

/-! ## An independent sibling -/

/-- **The term is shared by the queue.** Two waiting branches have decided `p 2` alike, and the term binds it to the other
value: both refuse. Renaming one branch and the term, and forgetting the sibling, lets the sibling accept. -/
theorem sibling_left :
    (bbfs none' (takes 2) 9 [mine, mine] [] start).answers.length = 0 ∧
    (bbfs none' (takes 3) 9 [yours, mine] [] start).answers.length = 1 ∧
    (bbfs none' (takes 3) 9 [yours, yours] [] start).answers.length = 0 := by decide
/-- The first branch has taken the alternative that makes nothing. The independent sibling will allocate the root `[3]` later, and
has used `p 2` in its own way. -/
def first : Branch := ⟨[(p 0, no), (p 2, no)], []⟩
def sibling : Branch := ⟨[(p 0, yes), (p 2, no)], []⟩
/-- **`p 3` is in neither map.** Renaming the first branch and the shared term sends the sibling's later allocation to `p 2`, which
the sibling holds: an answer is lost. Renaming the whole queue keeps it. -/
theorem sibling_later :
    (∀ b ∈ [first, sibling], [3] ∉ b.map.map (·.1.root)) ∧
    (bbfs none' (later [3]) 9 [first, sibling] [] start).answers.length = 2 ∧
    (bbfs none' (renT σ23 (later [3])) 9 [renB σ23 first, sibling] [] start).answers.length = 1 ∧
    (bbfs none' (renT σ23 (later [3])) 9 [renB σ23 first, renB σ23 sibling] [] start).answers.length = 2 := by decide +kernel
/-- A sibling may keep its names, or change them in its own way, when the term mentions neither. -/
theorem sibling_own (k : Nat) : HiddenResult none' (reads 0) (bbfs none' (reads 0) k [mine, mine] [] start)
    (bbfs none' (reads 0) k [yours, renB σ24 mine] [] start) :=
  round_hidden none' (reads_good 0) k
    (.cons ⟨σ23, ⟨by decide, fun j => by dsimp only; split <;> trivial⟩, rfl, mine_yours⟩
      (.cons ⟨σ24, ⟨by decide, fun j => by dsimp only; split <;> trivial⟩, rfl,
        related mine (wellScoped_sound (by decide)) (by decide) σ24⟩ .nil)) .nil
    ⟨.nil, rfl, rfl, rfl⟩

/-! ## The typing context -/

/-- Only `p 2` is a number. -/
def numbers : TypingCtx := fun q => if q = [2] then some (.data .nat) else none
def zeroAt (n : Nat) : LinAtom := ⟨[(p n, 1)], 0, .eq⟩
/-- **The context is renamed too.** With the old one, the post of the renamed atom is refused. -/
theorem context : preparePost numbers [] (zeroAt 2) = .ok [] ∧ preparePost numbers [] (renA σ23 (zeroAt 2)) = .refused .wrongType ∧
    preparePost (renS σ23 numbers) [] (renA σ23 (zeroAt 2)) = .ok [] := by decide

/-! ## Axioms -/

/-- info: 'Cleap.REP13.swap' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.REP13.swap
/-- info: 'Cleap.REP13.joint_ren' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP13.joint_ren
/-- info: 'Cleap.REP13.holds_ren' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP13.holds_ren
/-- info: 'Cleap.REP13.canon_ren' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP13.canon_ren
/-- info: 'Cleap.REP13.addBinds_ren' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP13.addBinds_ren
/-- info: 'Cleap.REP13.bprobe_ren' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP13.bprobe_ren
/-- info: 'Cleap.REP13.preparePost_ren' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP13.preparePost_ren
/-- info: 'Cleap.REP13.bdecide_ren' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP13.bdecide_ren
/-- info: 'Cleap.REP13.bbfs_ren' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP13.bbfs_ren
/-- info: 'Cleap.REP13.wellScoped_ren' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP13.wellScoped_ren
/-- info: 'Cleap.REP13.good_ren' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP13.good_ren
/-- info: 'Cleap.REP13.renT_back' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP13.renT_back
/-- info: 'Cleap.REP13.step_upTo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP13.step_upTo
/-- info: 'Cleap.REP13.round_upTo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP13.round_upTo
/-- info: 'Cleap.REP13.upTo_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP13.upTo_iff
/-- info: 'Cleap.REP13.renT_fixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP13.renT_fixed
/-- info: 'Cleap.REP13.round_hidden' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.REP13.round_hidden
/-- info: 'Cleap.Tests.REP13Rename.mine_yours' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.REP13Rename.mine_yours
/-- info: 'Cleap.Tests.REP13Rename.collision' does not depend on any axioms -/
#guard_msgs in #print axioms Cleap.Tests.REP13Rename.collision
/-- info: 'Cleap.Tests.REP13Rename.keys' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.REP13Rename.keys
/-- info: 'Cleap.Tests.REP13Rename.stale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.REP13Rename.stale
/-- info: 'Cleap.Tests.REP13Rename.alias_visible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.REP13Rename.alias_visible
/-- info: 'Cleap.Tests.REP13Rename.visible_moved' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Tests.REP13Rename.visible_moved
/-- info: 'Cleap.Tests.REP13Rename.fresh_too_early' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.REP13Rename.fresh_too_early
/-- info: 'Cleap.Tests.REP13Rename.fresh_for_both' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.REP13Rename.fresh_for_both
/-- info: 'Cleap.Tests.REP13Rename.sibling_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.REP13Rename.sibling_left
/-- info: 'Cleap.Tests.REP13Rename.sibling_later' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.REP13Rename.sibling_later
/-- info: 'Cleap.Tests.REP13Rename.sibling_own' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Cleap.Tests.REP13Rename.sibling_own
/-- info: 'Cleap.Tests.REP13Rename.context' depends on axioms: [propext] -/
#guard_msgs in #print axioms Cleap.Tests.REP13Rename.context

end Cleap.Tests.REP13Rename
