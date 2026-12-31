import Cleap.Bridge.M199Client
import Cleap.Bridge.M199Tighten
import Cleap.Bridge.NegFind

/-!
# Cleap.Tests.M199Tests: guards divided before the first search for a change of an input (steps M199 and M199A)

doc/TASK-LEAN-AFTER-1508.md M199; doc/reports/REPORT-M199.md, doc/reports/REPORT-M199A.md. The kernel checks each statement on rows; the replies of the finders are computed again in each build.
-/

namespace Cleap.Tests.M199Tests

open Cleap.Bridge.LeastPoint (Con Sol)
open Cleap.Bridge.M23Round (check)
open Cleap.Bridge.M167Repair (Answer)
open Cleap.Bridge.M167Seek (Question)
open Cleap.Bridge.M174Divide (tight)
open Cleap.Bridge.M189Retry (askBy plain retry whole)
open Cleap.Bridge.NegFind (Found commandLimits)
open Cleap.Bridge.M199Tighten

/-! ## The new common divisor

One unknown, and the open input behind it. -/

/-- `6 · x + 3 · need ≤ 7`. -/
def grows : Con := ⟨1, [6, 3], -7⟩

/-- **A negative constant and a changed common divisor.** First 3: `2 · x + need ≤ 2`. With 1 for the input the divisor is 6 in the written row, and 2 in the divided one. -/
theorem grows_tight : tight grows = ⟨1, [2, 1], -2⟩ ∧ fixed 1 1 grows = ⟨1, [6], -4⟩ ∧ fixed 1 1 (tight grows) = ⟨1, [2], -1⟩ := by decide

/-- Both are `x ≤ 0` in the end. -/
theorem grows_same : tight (fixed 1 1 grows) = ⟨1, [1], 0⟩ ∧ tight (fixed 1 1 (tight grows)) = ⟨1, [1], 0⟩ := by decide

/-- The theorem says so for every number. -/
example (m : Nat) : tight (fixed 1 m (tight grows)) = tight (fixed 1 m grows) := tight_fixed (by decide)

/-- **Once isn't enough**: before the second division the rows differ, though the same whole numbers satisfy them. -/
theorem once_differs : fixed 1 1 (tight grows) ≠ tight (fixed 1 1 grows) := by decide

/-- `6 · x + 2 · need ≤ 7` has the divisor 2, and `6 · x + 5 · need ≤ 7` has none until the number is known. -/
theorem later : tight ⟨1, [6, 5], -7⟩ = ⟨1, [6, 5], -7⟩ ∧ tight (fixed 1 1 ⟨1, [6, 5], -7⟩) = ⟨1, [1], 0⟩ := by decide

/-! ## Zero coefficients -/

/-- `3 · need ≤ 7`: the unknown isn't in the guard. -/
def zero : Con := ⟨1, [0, 3], -7⟩

/-- **Without an unknown the constants differ**, so `tight_fixed` needs its premise. -/
theorem zero_differs : tight (fixed 1 1 (tight zero)) = ⟨1, [0], -1⟩ ∧ tight (fixed 1 1 zero) = ⟨1, [0], -4⟩ := by decide

/-- They still say the same at every number of the input. -/
example (m x : Nat) : (fixed 1 m (tight zero)).holds [x] = (fixed 1 m zero).holds [x] := by rw [(fixed_tight (p := 1) (x := [x]) rfl m zero).1, fixed_holds (p := 1) (x := [x]) rfl]

/-- A guard with zeros only isn't divided, and a row that is too short has a zero for the input. -/
theorem zeros : tight ⟨1, [0, 0], 5⟩ = ⟨1, [0, 0], 5⟩ ∧ fixed 1 9 ⟨1, [4], -6⟩ = ⟨1, [4], -6⟩ := by decide

/-! ## A question that only the division settles

`4999 · a + 4999 · b + 1 ≤ 4999 · c ≤ 4999 · a + 4999 · b + 2500`: no whole numbers. The search on the written guards may try 1,000 divisions and stops, and so does the small second search. The input isn't in the guards, so no change of it helps. -/

def gap : Question := ⟨4, [⟨1, [4999, 4999, -4999, 0], 1⟩, ⟨2, [-4999, -4999, 4999, 0], -2500⟩], 4, .atLeast⟩

/-- `4999 · c ≤ 4999 · a + 4999 · b + 4999` instead: `c` is `a + b + 1`. -/
def fit : Question := { gap with rows := [⟨1, [4999, 4999, -4999, 0], 1⟩, ⟨2, [-4999, -4999, 4999, 0], -4999⟩] }

/-- What a finder says, with the evidence checked on the written rows. -/
def says (q : Question) (range : Option Nat) : Found → String
  | .no D => if check q.n (asked q range) D = none then "none, accepted" else "none, refused"
  | .yes y => if (asked q range).all (·.holds y) then "a plan" else "a wrong plan"
  | .stopped _ => "stopped"

/-- info: ("stopped", "stopped", "none, accepted") -/
#guard_msgs in
#eval (says gap none (askBy plain gap commandLimits none), says gap none (askBy retry gap commandLimits none), says gap none (askBy whole gap commandLimits none))
/-- info: ("a plan", "a plan") -/
#guard_msgs in
#eval (says fit none (askBy retry fit commandLimits none), says fit none (askBy whole fit commandLimits none))

/-- **The written rows and the divided ones exclude the same ranges.** -/
example (d : Nat) (y : List Nat) : Sol ((asked gap (some d)).map tight) y ↔ Sol (asked gap (some d)) y := asked_sol

/-! ## The command (step M199A)

`screws` with 8 bags. The first line is the command's. Before step M199A it was the second one, from the copy `M189Retry.retry`. -/

open Lean Elab Command Term in
/-- The line about an input that a finder brings, with the kernel's checks. -/
def by_ (f : Cleap.Bridge.M189Retry.Finder) (e : TermElabM Term) (x : Name) : TermElabM Unit := do
  let a ← Cleap.Bridge.NegShow.ask (← e)
  logInfo (((← Cleap.Bridge.M189Retry.change f a (← Cleap.Bridge.NegFind.Change.named a x) commandLimits).map (·.text (toString x))).getD "not read")

open Cleap.Bridge Cleap.Bridge.NegTable

/--
info: no result at this input, since these can't hold together:
  guard 1: 28001 ≤ 7000·boxes
  guard 2: 7000·boxes ≤ 29200
bags: no number helps while the other inputs stay as they are
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := bags) M199Client.screws.replyAny (Request.any (M199Client.screws.input 8)) (⟨0, defaultSchedule, 2⟩ : RunReport M199Client.screws.ctx M199Client.screws.L)
/-- info: bags: at least 15 more is needed (23), and whether that is enough is undecided, since alternative 1 of 1 is open (the fast search reached one of its own limits) -/
#guard_msgs in
run_elab by_ retry `(M199Client.screws.replyAny (Request.any (M199Client.screws.input 8)) (⟨0, defaultSchedule, 2⟩ : RunReport M199Client.screws.ctx M199Client.screws.L)) `bags

/-! With more left over there is a nearest number, and it is found as before. -/

/--
info: no result at this input, since these can't hold together:
  guard 1: 28001 ≤ 7000·boxes
  guard 2: 7000·boxes ≤ 31600
bags: exactly 1 more is enough (9); exactly 1 less is enough (7)
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
#logic_neg_find (changing := bags) M199Client.loose.replyAny (Request.any (M199Client.loose.input 8)) (⟨0, defaultSchedule, 2⟩ : RunReport M199Client.loose.ctx M199Client.loose.L)

/-! ## Adverse controls -/

/-- **Dividing without rounding the constant up is wrong**: `3 · x ≤ 2` would become `x ≤ 1`. -/
def careless (c : Con) : Con := { c with cs := c.cs.map (· / 3), k := c.k / 3 }

theorem careless_wrong : (careless ⟨1, [3], -2⟩).holds [1] = true ∧ (⟨1, [3], -2⟩ : Con).holds [1] = false ∧ (tight ⟨1, [3], -2⟩).holds [1] = false := by decide

/-- **Evidence about the divided rows is refused on the written ones.** With the divisions as its first lines (`M174Divide.lift`) it is accepted. -/
def lifting : Option (Bool × Bool) := match Cleap.Bridge.M144Stops.look gap.n ((asked gap none).map tight) commandLimits () with
  | (.no D, _) => some (check gap.n (asked gap none) D = none, check gap.n (asked gap none) (Cleap.Bridge.M174Divide.lift (asked gap none) D) = none)
  | _ => none

/-- info: some (false, true) -/
#guard_msgs in #eval lifting

/-- Two answers that contradict each other don't fit. -/
example : ¬ Fits .atLeast (.exactly 5) .never := id
example : ¬ Fits .atLeast (.exactly 5) (.atLeast 6) := by unfold Fits; decide

/-- info: 'Cleap.Bridge.M199Tighten.tight_fixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tight_fixed
/-- info: 'Cleap.Bridge.M199Tighten.fixed_tight_sol' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fixed_tight_sol
/-- info: 'Cleap.Bridge.M199Tighten.one_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms one_plain
/-- info: 'Cleap.Bridge.M199Tighten.fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fits

end Cleap.Tests.M199Tests
