import Cleap.Bridge.REP12Sites
import Cleap.Bridge.REP7Read
import Cleap.Bridge.REP2Follows
import Cleap.Tests.REP2Labels

/-!
# Cleap.Tests.REP12Sites: which differences in site numbers are harmless (step REP12)

doc/TASK-LEAN-PARALLEL-478.md, REP12; `Cleap/Bridge/REP12Moved.lean`, `Cleap/Bridge/REP12Sites.lean`.

**Part 1**: generated queries with a helper that makes no choice, and with others. For each, two things are written
by hand **before** the command that reads the text: `…Origins`, the places of its choices in the text, and `…Table`,
one row for each choice that can run: the generator's path, step C6's path, and the label. Paths have the innermost
number first. The computed correspondence is compared with the table, and the theorem holds at every level.

**Part 2**: numberings that no generator makes, one for each kind of difference.
-/

namespace Cleap.Tests.REP12Sites

open Cleap.Trace Cleap.Tests.TraceCount
open KicsLean (Answer ID Supply DecisionMap)

/-- A row: the generator's path, step C6's path, the label. -/
abbrev Table : Type := List (Supply × Supply × Nat)

/-- The places that a table gives to the generator's identities. -/
def Table.place (t : Table) : ID → Option Nat
  | .prog p => match t.find? fun r => r.1 == p with
    | some r => some r.2.2
    | none => none
  | .arg _ _ => none

/-- The numbering of the generator for a closed term. -/
abbrev gen {a : Ty} (e : Tm [] a) : Plan e := skipping e .nil 0

/-- **The table is the computed correspondence**, and its labels are the term's. -/
def Table.holds {a : Ty} (t : Table) (e : Tm [] a) (p : Plan e) : Bool :=
  decide (sitesOf e p = t.map fun r => (r.1, r.2.1)) && keepsPlaces e (sitesOf e p) t.place

theorem Table.places {a : Ty} {t : Table} {e : Tm [] a} {p : Plan e} (h : t.holds e p = true) :
    ∀ i j, By (sitesOf e p) i j → t.place i = placeOf e j :=
  keepsPlaces_by (Bool.and_eq_true_iff.mp h).2

/-- What a reading of a generated value says of the source's run, with the places of a table: the same value, the same
alternatives left and the same events, or both wait at the same place. -/
def RunsAs {a : Ty} (t : Table) (e : Tm [] a) (x : Own.L a) (ks : List Bool) : Prop :=
  TracksAt t.place (Own.outputs a) (drive x [] ks) (run e ks)

/-- **For a query that the generator numbers as `gen` says**: every list of alternatives, at every level, runs as
the text does, with the places of the table that was written by hand. -/
theorem runs_as {a : Ty} {t : Table} {e : Tm [] a} (h : t.holds e (gen e) = true) {x : Nat → Own.L a}
    (hx : ∀ n, x n = planned e (gen e) n) (n : Nat) (ks : List Bool) : RunsAs t e (x n) ks := by
  rw [hx n]
  exact (follows_skipping e n).run_places (Table.places h) ks

/-- Where the numbers of `gen` are step C6's, the literal statement holds. -/
theorem literal {a : Ty} {e : Tm [] a} {n : Nat} {x : Own.L a} (h : ∀ x ∈ sitesOf e (gen e), x.1 = x.2)
    (hx : x = planned e (gen e) n) : Follows (Own.outputs a) x e n := hx ▸ follows_of_same e _ h n

/-- Where a run waits at one of step C6's paths that the generator doesn't use for the same choice, it doesn't. -/
theorem not_literal {a : Ty} {e : Tm [] a} {n : Nat} {x : Own.L a} (ks : List Bool) {q : Supply}
    (h : Distinct (sitesOf e (gen e))) (hx : x = planned e (gen e) n)
    (hj : whole a (target e n) [] ks = .need (.prog q)) (hq : (q, q) ∉ sitesOf e (gen e)) :
    ¬ Follows (Own.outputs a) x e n := hx ▸ not_literal_of_site e _ h n ks hj hq

/-! # Part 1: generated queries -/

/-! ## A choice-free helper before a choice -/

def beforeOrigins : List Pos := [⟨1, 15⟩]
/-- C6 gives the call number 0 and the choice number 1; the generator gives the choice number 0. -/
def beforeTable : Table := [([0], [1], 1)]

#guard_msgs (drop info) in
#logic_written
@[logic] def fixedB : Bool := true
@[logic] def hBefore : Bool × Bool := (fixedB, false <|> true)
#logic_written_end

example : hBefore.written.origins = beforeOrigins := rfl
example : beforeTable.holds hBefore.written.source (gen hBefore.written.source) = true := by decide
theorem hBefore_runs (n : Nat) (ks : List Bool) : RunsAs beforeTable hBefore.written.source (hBefore.L n Supply.root) ks :=
  runs_as (by decide) (fun _ => rfl) n ks
/-- Literally it doesn't follow, and `#logic_follows` still refuses it. -/
theorem hBefore_not (n : Nat) : ¬ Follows (Own.outputs Bits) (hBefore.L n Supply.root) hBefore.written.source n :=
  not_literal [] (by decide) rfl rfl (by decide)
#guard_msgs (drop error) in
#logic_follows hBefore against hBefore.written.source as follows

/-! ## The helper after the choice -/

def afterOrigins : List Pos := [⟨1, 7⟩]
/-- Nothing is numbered after the call, so the numbers agree. -/
def afterTable : Table := [([0], [0], 1)]

#guard_msgs (drop info) in
#logic_written
@[logic] def fixedA : Bool := true
@[logic] def hAfter : Bool × Bool := (false <|> true, fixedA)
#logic_written_end

example : hAfter.written.origins = afterOrigins := rfl
example : afterTable.holds hAfter.written.source (gen hAfter.written.source) = true := by decide
theorem hAfter_runs (n : Nat) (ks : List Bool) : RunsAs afterTable hAfter.written.source (hAfter.L n Supply.root) ks :=
  runs_as (by decide) (fun _ => rfl) n ks
/-- The numbers are step C6's, so the literal command accepts it. -/
theorem hAfter_literal (n : Nat) : Follows (Own.outputs Bits) (hAfter.L n Supply.root) hAfter.written.source n :=
  literal (by decide) rfl
#guard_msgs (drop info) in
#logic_follows hAfter against hAfter.written.source as follows

/-! ## The helper in one field only -/

def oneOrigins : List Pos := [⟨1, 8⟩, ⟨1, 25⟩]
/-- The call is in the first field, and the choices of both fields are shifted. -/
def oneTable : Table := [([0], [1], 1), ([1], [2], 2)]

#guard_msgs (drop info) in
#logic_written
@[logic] def fixedO : Bool := true
@[logic] def hOne : Bool × Bool := (fixedO <|> false, false <|> true)
#logic_written_end

example : hOne.written.origins = oneOrigins := rfl
example : oneTable.holds hOne.written.source (gen hOne.written.source) = true := by decide
theorem hOne_runs (n : Nat) (ks : List Bool) : RunsAs oneTable hOne.written.source (hOne.L n Supply.root) ks :=
  runs_as (by decide) (fun _ => rfl) n ks
/-- Literally it doesn't follow, and `#logic_follows` still refuses it. -/
theorem hOne_not (n : Nat) : ¬ Follows (Own.outputs Bits) (hOne.L n Supply.root) hOne.written.source n :=
  not_literal [] (by decide) rfl rfl (by decide)
#guard_msgs (drop error) in
#logic_follows hOne against hOne.written.source as follows

/-! ## A helper that makes a choice -/

def allocOrigins : List Pos := [⟨0, 6⟩, ⟨1, 14⟩]
/-- This call takes a number on both sides. -/
def allocTable : Table := [([0, 0], [0, 0], 1), ([1], [1], 2)]

#guard_msgs (drop info) in
#logic_written
@[logic] def pickL : Bool := false <|> true
@[logic] def hAlloc : Bool × Bool := (pickL, false <|> true)
#logic_written_end

example : hAlloc.written.origins = allocOrigins := rfl
example : allocTable.holds hAlloc.written.source (gen hAlloc.written.source) = true := by decide
theorem hAlloc_runs (n : Nat) (ks : List Bool) : RunsAs allocTable hAlloc.written.source (hAlloc.L n Supply.root) ks :=
  runs_as (by decide) (fun _ => rfl) n ks
/-- The numbers are step C6's, so the literal command accepts it. -/
theorem hAlloc_literal (n : Nat) : Follows (Own.outputs Bits) (hAlloc.L n Supply.root) hAlloc.written.source n :=
  literal (by decide) rfl
#guard_msgs (drop info) in
#logic_follows hAlloc against hAlloc.written.source as follows

/-! ## A shared choice over the helper's result -/

def sharedOrigins : List Pos := [⟨1, 28⟩]
/-- One entry, though the choice is read twice. -/
def sharedTable : Table := [([0], [1], 1)]

#guard_msgs (drop info) in
#logic_written
@[logic] def fixedS : Bool := true
@[logic] def hShared : Bool × Bool := let r := fixedS; let x := r <|> false; (x, x)
#logic_written_end

example : hShared.written.origins = sharedOrigins := rfl
example : sharedTable.holds hShared.written.source (gen hShared.written.source) = true := by decide
theorem hShared_runs (n : Nat) (ks : List Bool) : RunsAs sharedTable hShared.written.source (hShared.L n Supply.root) ks :=
  runs_as (by decide) (fun _ => rfl) n ks
/-- Literally it doesn't follow, and `#logic_follows` still refuses it. -/
theorem hShared_not (n : Nat) : ¬ Follows (Own.outputs Bits) (hShared.L n Supply.root) hShared.written.source n :=
  not_literal [] (by decide) rfl rfl (by decide)
#guard_msgs (drop error) in
#logic_follows hShared against hShared.written.source as follows

/-! ## Two fresh calls with the helper between them -/

def twoOrigins : List Pos := [⟨1, 6⟩]
/-- One operator, two entries: the calls stay apart, and the inner number 0 is the same below each. -/
def twoTable : Table := [([0, 0], [0, 0], 1), ([0, 1], [0, 2], 1)]

#guard_msgs (drop info) in
#logic_written
@[logic] def fixedT : Bool := true
@[logic] def pickT : Bool := false <|> true
@[logic] def hTwo : Bool × (Bool × Bool) := (pickT, (fixedT, pickT))
#logic_written_end

example : hTwo.written.origins = twoOrigins := rfl
example : twoTable.holds hTwo.written.source (gen hTwo.written.source) = true := by decide
theorem hTwo_runs (n : Nat) (ks : List Bool) : RunsAs twoTable hTwo.written.source (hTwo.L n Supply.root) ks :=
  runs_as (by decide) (fun _ => rfl) n ks
/-- Literally it doesn't follow, and `#logic_follows` still refuses it. -/
theorem hTwo_not (n : Nat) : ¬ Follows (Own.outputs (.pair .bit Bits)) (hTwo.L n Supply.root) hTwo.written.source n :=
  not_literal [false] (by decide) rfl rfl (by decide)
#guard_msgs (drop error) in
#logic_follows hTwo against hTwo.written.source as follows

/-! ## The helper below another call -/

def deepOrigins : List Pos := [⟨1, 15⟩]
/-- Both parts of the path are shifted. -/
def deepTable : Table := [([0, 0], [1, 1], 1)]

#guard_msgs (drop info) in
#logic_written
@[logic] def fixedD : Bool := true
@[logic] def innerD : Bool × Bool := (fixedD, false <|> true)
@[logic] def hDeep : Bool × (Bool × Bool) := (fixedD, innerD)
#logic_written_end

example : hDeep.written.origins = deepOrigins := rfl
example : deepTable.holds hDeep.written.source (gen hDeep.written.source) = true := by decide
theorem hDeep_runs (n : Nat) (ks : List Bool) : RunsAs deepTable hDeep.written.source (hDeep.L n Supply.root) ks :=
  runs_as (by decide) (fun _ => rfl) n ks
/-- Literally it doesn't follow, and `#logic_follows` still refuses it. -/
theorem hDeep_not (n : Nat) : ¬ Follows (Own.outputs (.pair .bit Bits)) (hDeep.L n Supply.root) hDeep.written.source n :=
  not_literal [] (by decide) rfl rfl (by decide)
#guard_msgs (drop error) in
#logic_follows hDeep against hDeep.written.source as follows

/-! ## A helper whose choice nothing demands -/

def quietOrigins : List Pos := [⟨0, 15⟩, ⟨1, 15⟩]
/-- It isn't choice-free: the generator hands it a supply, whether or not the choice runs. -/
def quietTable : Table := [([0, 0], [0, 0], 1), ([1], [1], 2)]

set_option linter.unusedVariables false in
#guard_msgs (drop info) in
#logic_written
@[logic] def quietQ : Bool := let x := false <|> true; true
@[logic] def hQuiet : Bool × Bool := (quietQ, false <|> true)
#logic_written_end

example : hQuiet.written.origins = quietOrigins := rfl
example : quietTable.holds hQuiet.written.source (gen hQuiet.written.source) = true := by decide
theorem hQuiet_runs (n : Nat) (ks : List Bool) : RunsAs quietTable hQuiet.written.source (hQuiet.L n Supply.root) ks :=
  runs_as (by decide) (fun _ => rfl) n ks
/-- The numbers are step C6's, so the literal command accepts it. -/
theorem hQuiet_literal (n : Nat) : Follows (Own.outputs Bits) (hQuiet.L n Supply.root) hQuiet.written.source n :=
  literal (by decide) rfl
#guard_msgs (drop info) in
#logic_follows hQuiet against hQuiet.written.source as follows

/-! ### What is demanded, read off the generated query

The kernel computes these at level 0; the theorems above say the same of every level. -/

/-- A reading of the generated query, as the decisions made and the rest. -/
def decided {α : Type} : Walk α → Option (List (ID × Bool) × List Bool)
  | .ok _ D ks => some ((D.map fun d => (d.1, altOf d.2)).reverse, ks)
  | _ => none
/-- The identity that a reading waits for. -/
def waitsFor {α : Type} : Walk α → Option ID
  | .need i => some i
  | _ => none

theorem waits_of {α : Type} {w : Walk α} {i : ID} (h : waitsFor w = some i) : w = .need i := by
  cases w <;> first | cases h | exact absurd h (fun h => nomatch h)
  rfl

/-- The generator's `[0]` and the text's event at place 1; the alternatives after it are left. -/
example : decided (drive (hBefore.L 0 Supply.root) [] [true, false]) = some ([(.prog [0], true)], [false]) := by
  decide +kernel
example : events hBefore.written.source [true] = [⟨1, true⟩] := rfl
example : waitsFor (drive (hBefore.L 0 Supply.root) [] []) = some (.prog [0]) ∧
    waitsFor (drive (target hBefore.written.source 0) [] []) = some (.prog [1]) := by decide +kernel
/-- Two fresh calls: two decisions, and they may differ. -/
example : decided (drive (hTwo.L 0 Supply.root) [] [false, true]) =
    some ([(.prog [0, 0], false), (.prog [0, 1], true)], []) := by decide +kernel
/-- The shared choice: one decision for two reads. -/
example : decided (drive (hShared.L 0 Supply.root) [] [true, false]) = some ([(.prog [0], true)], [false]) := by
  decide +kernel
/-- The unused choice of `quietQ` has a row in the table and no decision in any run. -/
example : decided (drive (hQuiet.L 0 Supply.root) [] [false, true]) = some ([(.prog [1], false)], [true]) := by
  decide +kernel

/-! # Part 2: other differences

`numbered e 0` is step C6's numbering of `e`. The terms are those of steps C6 and REP2. -/

/-- What literal equality accepts of a list, what it accepts when the reference leaves out the uses of code without
a choice, and what a one-to-one relation accepts. -/
def accepted {a : Ty} (e : Tm [] a) (p : Plan e) : Bool × Bool × Bool :=
  ((sitesOf e p).all fun x => decide (x.1 = x.2),
    (sites e p (gen e) .nil Supply.root Supply.root).all fun x => decide (x.1 = x.2), decide (Distinct (sitesOf e p)))

/-! ## The generator's own numbers -/

example : accepted hBefore.written.source (gen _) = (false, true, true) ∧
    accepted hDeep.written.source (gen _) = (false, true, true) ∧
    accepted hAlloc.written.source (gen _) = (true, true, true) := by decide
/-- Step C6's own numbers, against the reference that leaves some out: the reverse of the first line. -/
example : accepted hBefore.written.source (numbered _ 0) = (true, false, true) := by decide

/-! ## A gap: the numbers are shifted, for no reason that the program shows -/

/-- `p5` is `(false <|> true, false <|> true)`, numbered 0 and 1. -/
def gap : Plan p5 := ((3, (), ()), (7, (), ()))
example : accepted p5 gap = (false, false, true) := by decide
theorem gap_order : Increasing (sitesOf p5 gap) :=
  .cons (fun y hy => by
      cases List.mem_singleton.mp hy
      exact ⟨⟨[], [], [], 3, 7, rfl, rfl, by decide⟩, [], [], [], 0, 1, rfl, rfl, by decide⟩)
    (.cons (fun _ h => (List.not_mem_nil h).elim) .nil)
theorem gap_follows (n : Nat) : FollowsBy (By (sitesOf p5 gap)) (Own.outputs Bits) (planned p5 gap n) p5 n :=
  followsBy_sites p5 gap gap_order.distinct n

/-! ## Two live sites exchanged -/

def swapped : Plan p5 := ((1, (), ()), (0, (), ()))
example : sitesOf p5 swapped = [([1], [0]), ([0], [1])] := rfl
example : accepted p5 swapped = (false, false, true) := by decide
theorem swapped_follows (n : Nat) :
    FollowsBy (By (sitesOf p5 swapped)) (Own.outputs Bits) (planned p5 swapped n) p5 n :=
  followsBy_sites p5 swapped (by decide) n
/-- **The order isn't kept.** So a relation that has to keep the order refuses this, and one that has to be one to
one doesn't. -/
theorem swapped_order : ¬ Increasing (sitesOf p5 swapped) := fun h => by
  have h := (List.pairwise_cons.mp h).1 ([0], [1]) (List.mem_singleton.mpr rfl)
  exact h.1.asymm ⟨[], [], [], 0, 1, rfl, rfl, by decide⟩
theorem swapped_not (n : Nat) : ¬ Follows (Own.outputs Bits) (planned p5 swapped n) p5 n :=
  not_literal_of_site p5 swapped (by decide) n [] rfl (by decide)

/-- **A renaming doesn't excuse a wrong place.** The place table for the exchanged numbers is the exchanged one;
the other is refused, before any run and at the first event of each run. -/
example : keepsPlaces p5 (sitesOf p5 swapped) (Table.place [([1], [0], 1), ([0], [1], 2)]) = true ∧
    keepsPlaces p5 (sitesOf p5 swapped) (Table.place [([0], [0], 1), ([1], [1], 2)]) = false := by decide

/-! ## Two fresh calls joined -/

/-- `twice` calls one piece of code twice. Here both calls take the number 0. -/
def joined : Plan twice := ((0, (), ()), (some 0, some 0))
example : sitesOf twice joined = [([0, 0], [0, 0]), ([0, 0], [0, 1])] := rfl
example : accepted twice joined = (false, false, false) := by decide
/-- **No relation whatever**: the joined program is finished after one alternative, and the source waits. -/
theorem joined_none (ρ : Corr) : ¬ FollowsBy ρ (Own.outputs Bits) (planned twice joined 0) twice 0 :=
  no_relation [false] (by decide +kernel) ρ
/-- Calls without a number of their own join in the same way. -/
example : accepted twice ((0, (), ()), (none, none)) = (false, false, false) := by decide

/-! ## A shared choice split -/

/-- `p4` is `let x := false <|> true; (x, x)`, and `p5` asks twice. -/
theorem split_none (ρ : Corr) :
    ¬ FollowsBy ρ (Own.outputs Bits) (planned p5 (numbered p5 0) 0) p4 0 :=
  no_relation [false] (by decide +kernel) ρ
/-- And the other way round. -/
theorem merged_none (ρ : Corr) :
    ¬ FollowsBy ρ (Own.outputs Bits) (planned p4 (numbered p4 0) 0) p5 0 :=
  no_relation [false] (by decide +kernel) ρ

/-! ## One number for two choices that never run together

The hardest case: the answers, the alternatives left and the waiting are right in **every** run, and each run has a
renaming of its own. There is no renaming for all of them. -/

/-- `if c then … else …` with a choice in each branch: numbered 0, 1 and 2. -/
def fork : Tm [] Bit := .ite (coin 1) (coin 2) (coin 3)
def forkJoined : Plan fork := ((0, (), ()), (1, (), ()), (1, (), ()))
example : sitesOf fork forkJoined = [([0], [0]), ([1], [1]), ([1], [2])] := rfl
example : accepted fork forkJoined = (false, false, false) := by decide

/-- Every run ends alike. -/
theorem fork_same : ∀ ks, sameRun (Own.outputs Bit) (drive (planned fork forkJoined 0) [] ks) (run fork ks) = true
  | [] => by decide +kernel
  | [false] => by decide +kernel
  | [true] => by decide +kernel
  | false :: false :: ks => sameRun_app (ks := [false, false]) ks (by decide +kernel) (by decide +kernel)
  | false :: true :: ks => sameRun_app (ks := [false, true]) ks (by decide +kernel) (by decide +kernel)
  | true :: false :: ks => sameRun_app (ks := [true, false]) ks (by decide +kernel) (by decide +kernel)
  | true :: true :: ks => sameRun_app (ks := [true, true]) ks (by decide +kernel) (by decide +kernel)

/-- Each run by itself has a renaming: `[1]` is place 2 in the first and place 3 in the second. -/
example : decided (drive (planned fork forkJoined 0) [] [false, true]) =
      some ([(.prog [0], false), (.prog [1], true)], []) ∧
    decided (drive (target fork 0) [] [false, true]) = some ([(.prog [0], false), (.prog [1], true)], []) ∧
    decided (drive (planned fork forkJoined 0) [] [true, true]) =
      some ([(.prog [0], true), (.prog [1], true)], []) ∧
    decided (drive (target fork 0) [] [true, true]) = some ([(.prog [0], true), (.prog [2], true)], []) := by
  decide +kernel

/-- **No one-to-one relation**: the number 1 waits for place 2 in one run and for place 3 in the other. -/
theorem fork_none (ρ : Corr) (hρ : OneToOne ρ) :
    ¬ FollowsBy ρ (Own.outputs Bit) (planned fork forkJoined 0) fork 0 :=
  no_oneToOne [false] [true] (i := .prog [1]) (j := .prog [1]) (j' := .prog [2]) (by decide)
    (waits_of (by decide +kernel)) (target_waits rfl) (waits_of (by decide +kernel)) (target_waits rfl) ρ hρ

/-! ## A demand without a partner -/

/-- A list that forgets the second choice. It is one to one, and that isn't enough: after one decision the query
waits for `[1]`, for which the list has nothing. -/
def short : Sites := [([0], [0])]
example : Distinct short := by decide
example : partner short [1] = none ∧ moveMap short [(.prog [1], dec true)] = none ∧
    moveMap short [(.prog [0], dec true)] = some [(.prog [0], dec true)] := by decide
theorem short_not : ¬ FollowsBy (By short) (Own.outputs Bits) (planned p5 (numbered p5 0) 0) p5 0 := fun h => by
  obtain ⟨x, hx, hi, _⟩ := h.waits [false] (i := .prog [1]) (j := .prog [1]) (waits_of (by decide +kernel))
    (target_waits rfl)
  cases List.mem_singleton.mp hx
  exact absurd hi (by decide)

/-! ## Unused positions -/

/-- `let x := (choice 1); (choice 2)`: the first one never runs. -/
def idle : Tm [] Bit := .letS (coin 1) (coin 2)
/-- Shifted by any amount it does no harm. -/
def shifted : Plan idle := ((9, (), ()), (0, (), ()))
example : accepted idle shifted = (false, false, true) := by decide
/-- The order counts the unused choice too, and refuses this. -/
theorem shifted_order : ¬ Increasing (sitesOf idle shifted) := fun h => by
  have h := (List.pairwise_cons.mp h).1 ([0], [1]) (List.mem_singleton.mpr rfl)
  exact h.1.asymm ⟨[], [], [], 0, 9, rfl, rfl, by decide⟩
theorem shifted_follows (n : Nat) :
    FollowsBy (By (sitesOf idle shifted)) (Own.outputs Bit) (planned idle shifted n) idle n :=
  followsBy_sites idle shifted (by decide) n
/-- **The check is stricter than it has to be**: with the number of the live choice the list has a path twice and is
refused, though no run ever sees the unused one. -/
def clash : Plan idle := ((0, (), ()), (0, (), ()))
example : accepted idle clash = (false, false, false) := by decide
theorem clash_follows (n : Nat) : FollowsBy (By [([0], [1])]) (Own.outputs Bit) (planned idle clash n) idle n :=
  followsBy_of_moved (Distinct.oneToOne (by decide)) (Moved.choice2 (a := .bit)
    (x := fun _ => _root_.Bool.L.false) (y := fun _ => _root_.Bool.L.true) (x' := fun _ => kics.lit false)
    (y' := fun _ => kics.lit true) ⟨_, List.mem_singleton.mpr rfl, rfl, rfl⟩ MovedBit.false MovedBit.true)

/-! ## Equal answers say nothing

`false <|> true` and `true <|> false` have the same answers, each once. They aren't related, under any relation. -/

def turned : Tm [] Bit := .choice 1 (.lit true) (.lit false)
example : (traces (coin 1) 1).map (fun l => (l.map Prod.snd).count true) = some 1 ∧
    (traces turned 1).map (fun l => (l.map Prod.snd).count true) = some 1 ∧
    (traces (coin 1) 1).map (fun l => (l.map Prod.snd).count false) = some 1 ∧
    (traces turned 1).map (fun l => (l.map Prod.snd).count false) = some 1 := by decide
theorem turned_none (ρ : Corr) :
    ¬ FollowsBy ρ (Own.outputs Bit) (planned (coin 1) (numbered (coin 1) 0) 0) turned 0 :=
  no_relation [false] (by decide +kernel) ρ

/-! ## Axioms (pinned) -/

/-- info: 'Cleap.Tests.REP12Sites.hTwo_runs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hTwo_runs
/-- info: 'Cleap.Tests.REP12Sites.hTwo_not' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hTwo_not
/-- info: 'Cleap.Tests.REP12Sites.fork_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fork_none
/-- info: 'Cleap.Tests.REP12Sites.joined_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms joined_none

end Cleap.Tests.REP12Sites
