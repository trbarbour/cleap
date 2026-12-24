import Cleap.Bridge.REP5Basis
import Cleap.Tests.REP3Boundary

/-!
# Cleap.Tests.REP5Regressions: which observation tells which programs apart (step REP5)

doc/TASK-REP5.md. The table of the brief, computed. A row has two programs, a column a client and a strength of
observation.

* **Strengths** (`Seen`), each weaker than the next: which values there are; how many times each; the lists of
  alternatives, with their values; the events with their places, and where a run waits.
* **Clients**: the whole pair, `p.1`, `p.2`, and the shared pair with its second bit first.

The second section has the constructor test (`seen`): it tells two programs apart that no client of step C6 does.
The third has failure, which the language of step C6 doesn't have.
-/

namespace Cleap.Tests.REP5Regressions

open Cleap.Trace Cleap.Trace.Obs Cleap.Tests.TraceCount Cleap.Tests.REP3Boundary

/-! ## The table -/

/-- What two programs have in common at each strength. -/
structure Seen where
  values : Bool
  numbers : Bool
  lists : Bool
  places : Bool
  deriving DecidableEq, Repr

/-- Computed from all traces with at most `d` alternatives. `places` is `Agree`, by `agree_of_bound`. -/
def compare {a : Ty} (d : Nat) (e e' : Tm [] a) : Option Seen :=
  match traces e d, traces e' d with
  | some l, some l' =>
    let vs := l.map Prod.snd
    let vs' := l'.map Prod.snd
    some ⟨vs.all (fun v => decide (v ∈ vs')) && vs'.all fun v => decide (v ∈ vs),
      (vs ++ vs').all fun v => decide (vs.count v = vs'.count v),
      l.all (fun t => decide (t ∈ l')) && l'.all fun t => decide (t ∈ l), agreeTo d e e'⟩
  | _, _ => none

/-- A row of the table: the four clients of a pair of bits. -/
def row (d : Nat) (e e' : Tm [] Bits) : List (Option Seen) :=
  [compare d e e', compare d (.fst e) (.fst e'), compare d (.snd e) (.snd e'),
    compare d (.letS e backward) (.letS e' backward)]

/-- Nothing tells the programs apart. -/
def same : Option Seen := some ⟨true, true, true, true⟩
/-- The values are the same, and their numbers aren't. -/
def number : Option Seen := some ⟨true, false, false, false⟩
/-- The values differ. -/
def value : Option Seen := some ⟨false, false, false, false⟩
/-- The same values as often, from other alternatives. -/
def list : Option Seen := some ⟨true, true, false, false⟩
/-- Only the places differ. -/
def place : Option Seen := some ⟨true, true, true, false⟩

/-- **REP3's `A` and `B`**, `(coin, false)` and `(false, false) <|> (true, false)`: `p.2` has one value once, or twice.
The shared pair with its second bit first asks for the same choice, and agrees. -/
theorem row_AB : row 1 (A false true false) (B false true false) = [same, same, number, same] := by decide

/-- **One shared coin and two coins** at one place: each field agrees, and the pairs don't. -/
theorem row_shared : row 2 p4 twice = [value, same, same, value] := by decide

/-- **One value and two equal alternatives**: the number of ways, for whoever demands the bit. -/
def one : Tm [] Bits := .pair (.lit false) (.lit false)
def twoWays : Tm [] Bits := .pair (zz 1) (.lit false)
theorem row_equal : row 1 one twoWays = [number, number, same, number] := by decide

/-- **C6's two errors that make up for each other**: the whole result has the same values, numbers and lists. The places
tell, or a client that asks for one of the two pairs. -/
theorem row_mutant : compare 3 TraceCount.whole wholeM = place ∧
    compare 3 (.fst TraceCount.whole) (.fst wholeM) = number ∧
    compare 3 (.snd TraceCount.whole) (.snd wholeM) = number := by
  decide

/-- **REP1's exchanged places**: only the places tell, in every client that asks for a bit. -/
def exchanged : Tm [] Bits := .pair (coin 2) (coin 1)
theorem row_exchanged : row 2 p5 exchanged = [place, place, place, place] := by decide

/-- Two coins at one place. The first field demands `u`, then `v`, and returns `v`; the second demands the
outer coin. -/
def order (u v : Var [.shared Bit, .shared Bit] (.shared Bit)) : Tm [] Bits :=
  .letS (coin 1) (.letS (coin 1) (.pair
    (.ite (.var u) (.var v) (.var v))
    (.ite (.var (.there .here)) (.lit false) (.lit false))))

/-- **The order of two demands**, `inOrder` and `outOfOrder` of `Cleap/Tests/REP5Independent.lean`: only the shared pair
with its second bit first tells, by which alternatives give which value. The values and their numbers are the same. -/
theorem row_order : row 2 (order (.there .here) .here) (order .here (.there .here)) = [same, same, same, list] := by
  decide

/-! ## The constructor test -/

/-- **No client of step C6 tells `let x := coin; (x, x)` from the choice of the two diagonal pairs**, with the pair
shared or run at each use. This is `diagonal_agrees` of step REP3 for every client. -/
theorem diagonal_clients : (∀ {b : Ty} (t : Tm [.shared Bits] b), Agree (.letS p4 t) (.letS diagonal t)) ∧
    (∀ {b : Ty} (t : Tm [.code Bits] b), Agree (.letN p4 t) (.letN diagonal t)) :=
  bits_iff.mp ⟨agree_of_bound 1 (by decide), agree_of_bound 1 (by decide), agree_of_bound 1 (by decide),
    agree_of_bound 1 (by decide)⟩

/-- **The constructor test does**: one pair is there at once, the other waits for the choice. This is
`diagonal_seen`. -/
theorem diagonal_seen_differs : ¬ SameFor (S := true) (.seen rfl .hole) p4 diagonal := fun h => (h 0 []).elim

/-- **So `seen` isn't a program of step C6**: no client of a shared pair does what it does, for all programs. -/
theorem seen_not_definable : ¬ ∃ t : Tm [.shared Bits] Bit, ∀ e : Tm [] Bits, ∀ ks,
    Same (placeOf e) (Log (placeOf e)) (run (.letS e t) ks)
      ((Client.seen (S := true) rfl .hole).obs e 0 ks) := fun ⟨t, h⟩ =>
  (outcome_iff (h p4 []) (h diagonal [])).mp (diagonal_clients.1 t []) |>.elim

/-- **The basis with and without it**: without `seen` the two programs agree for every consumer, with it they don't. -/
theorem diagonal_grammars : (∀ {b : Ty} (k : Client false Bits b), SameFor k p4 diagonal) ∧
    ¬ ∀ {b : Ty} (k : Client true Bits b), SameFor k p4 diagonal :=
  ⟨fun k => (sameFor_iff k _ _).mpr ((agree_shared k _ _).mp (diagonal_clients.1 _)),
    fun h => diagonal_seen_differs (h _)⟩

/-- **Two constants**: `const` ignores the hole, and nothing tells any two programs apart with it. A constant truth
table demands its bit, and shows the choice in it. -/
theorem constants : (∀ (v : Bool) (e e' : Tm [] Bit), SameFor (S := false) (.const v) e e') ∧
    ¬ SameFor (S := false) (.post (fun _ => false) .hole) (zz 1) (.lit false) :=
  ⟨fun _ _ _ _ _ => ⟨rfl, rfl, rfl⟩, fun h => (h 0 []).elim⟩

/-! ## Failure and cuts: outside the language

The language of step C6 has no failure and no unknowns, so these are target terms, and the observation is what a search
returns: answers and flags. With no answers, only the flags tell a finished search from one that was cut. -/

section Cuts
open KicsLean (ID NonDet Flags)

abbrev BitL := KicsLean.Bool.L

/-- The outcome of a search: how many answers, and the flags. -/
def searched (t : Nat → BitL) (budget : Nat) : Nat × Flags :=
  let r := KicsLean.searchAt (fun n _ => t n) 0 budget
  (r.answers.length, r.flags)

/-- A test that fails at once, though an unknown bit is asked for after it, against the same with the unknown first. -/
def failFirst : Nat → BitL := fun _ => .fail
def slowFirst : Nat → BitL := fun n => iteL n (fun _ => .fail) (fun _ => .fail) (.hole (.prog [0]))

/-- **At level zero both searches return nothing.** The failure is complete, and the unknown bit was cut: the flag
`narrowingCut` is the only observation that tells. At level one both are complete. -/
theorem cut_flag : searched failFirst 10 = (0, Flags.none) ∧ searched slowFirst 10 = (0, ⟨true, false, false⟩) ∧
    (KicsLean.searchAt (fun n _ => slowFirst n) 1 10).flags = Flags.none := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- With a small node budget it is the flag `budgetCut`: one node is enough for the failure, and not for a choice of
two failures. -/
theorem budget_flag : searched failFirst 1 = (0, Flags.none) ∧
    searched (fun _ => .choice (.prog [0]) [0, 0] fun _ => .fail) 1 = (0, ⟨false, true, false⟩) := by
  refine ⟨?_, ?_⟩ <;> decide +kernel

end Cuts

/-- info: 'Cleap.Tests.REP5Regressions.diagonal_clients' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms diagonal_clients
/-- info: 'Cleap.Tests.REP5Regressions.seen_not_definable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms seen_not_definable

end Cleap.Tests.REP5Regressions
