import Cleap.Bridge.M34Tests
import Cleap.Bridge.M92Joint
import Cleap.Bridge.M104Work

/-!
# Cleap.Bridge.M104Tests: what a table says of a step's work, and what it doesn't (step M104)

doc/TASK-LEAN-AFTER-867.md M104; doc/reports/REPORT-M104.md. The kernel counts here, and nothing is timed. `scripts/m104` has the measurement.
-/

open Cleap.Bridge.LeastPoint hiding Row
open Cleap.Bridge.M23Round (Src Row)
open Cleap.Bridge.M30Bound (Tab Eqn start)
open Cleap.Bridge.M57Bits (Op Run Tab.size)
open Cleap.Bridge.M92Joint (Notes)
open Cleap.Bridge.M104Work

namespace Cleap.Bridge.M104Tests

/-- Two equations and two columns. All entries are `c`, the entry of the step is 1, and the denominator is 1. -/
def square (c : Int) : Tab := ⟨1, [.unknown 0, .unknown 1], [⟨.row 0, [1, c], c⟩, ⟨.row 1, [c, c], c⟩]⟩

def leaves (c : Int) : Eqn := ⟨.row 0, [1, c], c⟩

/-- **Entries alone don't tell the work.** The same shape, once with small numbers and once with 1,000 digits. -/
theorem same_shape :
    entries (square 3) = entries (square (2 ^ 1000)) ∧ stepWork (square 3) (leaves 3) 0 = 8 ∧ stepWork (square (2 ^ 1000)) (leaves (2 ^ 1000)) 0 = 640 := by
  decide +kernel

/-- **Two numbers don't tell the length of the others.** The denominator and the step's entry are 1 in both tables, so `glance` sees no difference. `scan` does. -/
theorem glance_misses :
    glance (square 3) (leaves 3) 0 = glance (square (2 ^ 1000)) (leaves (2 ^ 1000)) 0 ∧ (scan (square 3)).bits = 2 ∧ (scan (square (2 ^ 1000))).bits = 1001 := by
  decide +kernel

/-- So a guess from `glance` is the same for both, with any rates. It can't be a bound for the work. -/
theorem same_guess (r : Rates) (a : Tally) :
    r.guess (a.add (glance (square 3) (leaves 3) 0)) = r.guess (a.add (glance (square (2 ^ 1000)) (leaves (2 ^ 1000)) 0)) := by rw [glance_misses.1]

/-! ## The guaranteed bound -/

/-- **For a client**: a round's first table, a limit that it is within, and an allowance of steps. The bound is there before the first step. -/
def client (n : Nat) (facts : List (Src × Row)) (h : ∀ f ∈ facts, f.2.1.length = n) (T fuel : Nat) (hT : Tab.size (start n facts) ≤ T) :
    Ceiling (Run.notes ((counted T).settle fuel (start n facts) 0)) := settle_ceiling fuel (fits_start n facts h) hT

/-- `a ≤ 9`, `3 ≤ 2 a + b` and `b ≤ a`. -/
def facts : List (Src × Row) := [(.row 0, ([1, 0], -9)), (.row 1, ([-2, -1], 3)), (.row 2, ([-1, 1], 0))]

/-- With 64 digits, so one word, and four steps allowed the bound is 108. One step is made, and takes 14. -/
theorem client_reads : (client 2 facts (by decide) 64 4 (by decide +kernel)).bound = 108 ∧ Run.notes ((counted 64).settle 4 (start 2 facts) 0) = 14 := by decide +kernel

/-- An equation and nine more, with 64 digits in each number. -/
def wide : Tab := ⟨2 ^ 63, (List.range 5).map .unknown, ⟨.row 0, List.replicate 5 (2 ^ 63), 2 ^ 63⟩ ::
  (List.range 9).map fun i => ⟨.row (i + 1), (-2 ^ 63) :: List.replicate 4 (2 ^ 63), 2 ^ 63⟩⟩

/-- **Without step M57's check the bound is wrong.** The table is within 64 digits, and the step makes longer numbers. It takes 198, and the bound for 64 digits is 180. -/
theorem check_needed :
    let p : Eqn := ⟨.row 0, List.replicate 5 (2 ^ 63), 2 ^ 63⟩
    Tab.size wide = 64 ∧ (Op.pivot wide p 0).need = 129 ∧ stepWork wide p 0 = 198 ∧ most 10 5 64 = 180 := by decide +kernel

/-! ## What isn't known before -/

/-- `2 a + b ≤ 3` in place of `3 ≤ 2 a + b`: the same shape and the same lengths. -/
def idle : List (Src × Row) := [(.row 0, ([1, 0], -9)), (.row 1, ([2, 1], -3)), (.row 2, ([-1, 1], 0))]

/-- **The number of steps isn't known at a round's start.** Two first tables look alike, in shape and in every length. One takes a step, and the other none. -/
theorem steps_unknown :
    scan (start 2 facts) = scan (start 2 idle) ∧ (start 2 facts).eqns.map (fun r => (M57Bits.numbers r).map M57Bits.len) = (start 2 idle).eqns.map (fun r => (M57Bits.numbers r).map M57Bits.len) ∧
    Run.notes ((counted 64).settle 4 (start 2 facts) 0) = 14 ∧ Run.notes ((counted 64).settle 4 (start 2 idle) 0) = 0 := by decide +kernel

/-! ## Steps that a report leaves out -/

/-- Step M34's request `nested`. -/
def nested : List Con := [⟨1, [2, -2], -5⟩, ⟨2, [-3, -5], 9⟩, ⟨3, [3, 5], -9⟩]

/-- It counts the steps, each before it is made. -/
def steps : Notes Nat Unit where
  start _ a := a
  op o a := match o with
    | .pivot .. => a + 1
    | .ratio .. => a
  event _ s := s

/-- **Where step M92's finder refuses a table while it looks for a bound, its report leaves out the steps since the last bound.** Here one step was made, and none is reported. The
second half is allowed the steps that were reported as left. -/
theorem unreported :
    let lim : M92Joint.Limits := { caps := ⟨⟨8, 40⟩, 40⟩ }
    let e := M92Joint.firstPart 2 nested lim steps 0 ()
    e.told.halt.isSome = true ∧ lim.pivots - e.ending.pivots = 0 ∧ e.ending.last.tables = 1 := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M104Work.settle_work' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms settle_work

/-- info: 'Cleap.Bridge.M104Work.step_ceiling' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms step_ceiling

end Cleap.Bridge.M104Tests
