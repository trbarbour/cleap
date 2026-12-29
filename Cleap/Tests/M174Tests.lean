import Cleap.Bridge.AddRefRec
import Cleap.Bridge.M98Client
import Cleap.Tests.M154Tests

/-!
# Cleap.Tests.M174Tests: each row divided by its common divisor before the search (step M174)

doc/reports/REPORT-M174.md, doc/reports/REPORT-M170A.md; doc/trace/M174.md, doc/trace/M170A.md. `boxes` and `boxesBare` are step M98's: boxes of 2,000 pieces, `k` pieces more than whole boxes hold.
-/

open Cleap.Source (Total Derives)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.LeastPoint (Con Sol)
open Cleap.Bridge.M174Divide

namespace Cleap.Tests.M174Tests

open Lean Meta Elab
open Cleap.Bridge.NegFind (Direct Target)
open Cleap.Bridge.M98Client
open Cleap.Tests.M154Tests (replied)

/-! ## The division -/

-- The rest of 1 is rounded up, and one of -1,999 to 0.
#guard tight ⟨2, [2000, 2000, -2000], 1⟩ = ⟨2, [1, 1, -1], 1⟩ && tight ⟨3, [-2000, -2000, 2000], -1999⟩ = ⟨3, [-1, -1, 1], 0⟩
-- Nothing to divide by: a common divisor of 1, no unknown at all, and the constant alone has one.
#guard [⟨1, [6, 10, 15], -31⟩, ⟨1, [0, 0], 4⟩, ⟨1, [], 4⟩, ⟨1, [1, -2], 4⟩].all fun c : Con => tight c = c
-- A divided row isn't divided again.
#guard [⟨1, [6, -10], 3⟩, ⟨1, [-2000], 1⟩, ⟨1, [12, 0, 18], -7⟩].all fun c : Con => tight c != c && tight (tight c) = tight c

/-- Whole boxes of `q`, with a rest `r` above 0 on one side and `q - 1` on the other: no whole number fits, whatever `q` is. In fractions one does. -/
theorem no_box {q r : Nat} (h : 0 < r) : ¬ ∃ z : Int, q * z + (r : Int) ≤ 0 ∧ -(q * z) + -(q - 1 : Int) ≤ 0 := by
  rintro ⟨z, h1, h2⟩
  -- `q * z ≤ -r < 0`, so `z ≤ -1`, and then `q * z ≤ -q`.
  have hz : z ≤ -1 := Int.not_lt.mp fun hz => by
    have := Int.mul_nonneg (Int.natCast_nonneg q) (show 0 ≤ z by omega)
    omega
  have := Int.mul_le_mul_of_nonneg_left hz (Int.natCast_nonneg q)
  omega

/-! ## The boxes -/

/-- The command's reply. -/
def asked (e : Term) : TermElabM String := return (← replied e fun a => NegFind.respond a).text

/--
info: no result at this input, since these can't hold together:
  guard 2: 2000·b + 2000·a + 1 ≤ 2000·t
  guard 3: 2000·t ≤ 2000·b + 2000·a + 1999
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
---
info: has a result: 5, with t = 5, b = 0 and a = 5
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
---
info: no result at this input, since these can't hold together:
  guard 2: 2000·b + 2000·a + 1999 ≤ 2000·t
  guard 3: 2000·t ≤ 2000·b + 2000·a + 1999
found by a search over whole numbers, not with the table, and checked by the kernel on the query itself
-/
#guard_msgs in
run_elab do
  for k in [1, 0, 1999] do logInfo (← asked (← `(boxesBare.replyAny (Request.any (boxesBare.input 5 $(quote k))) runBare)))

/-! ## What stays as it is

Without the divisions the search stops at the first of these boxes (step M174). Where no row has a common divisor it is the same search: `look_plain`. -/

#guard
  let lim := NegFind.commandLimits
  let gap : List Con := [⟨1, [0, 0, -1], 5⟩, ⟨2, [2000, 2000, -2000], 1⟩, ⟨3, [-2000, -2000, 2000], -1999⟩]
  match M144Stops.look 3 gap lim (), look 3 gap lim () with
  | (.stopped _, _), (.no _, _) => true
  | _, _ => false

/-! ## The evidence begins with the divisions, and the kernel refuses changed ones -/

/--
info: divided by [2000, 2000]
its own request: accepted
nothing left over: refused
another rest: refused
divided by 1000: refused
divided by 4000: refused
divided by 0: refused
without the first division: refused
-/
#guard_msgs in
run_elab do
  let ask (k : Nat) : TermElabM Term := `(boxesBare.replyAny (Request.any (boxesBare.input 5 $(quote k))) runBare)
  let a ← NegShow.ask (← ask 1) NegFind.findCmd
  let .ok (.direct d) ← (NegFind.answer (fun _ => pure ()) a NegFind.commandLimits).run | throwError "no answer"
  let .no ns gs m D := d | throwError "expected no result"
  let verdict (k : Nat) (d : Direct) : TermElabM String := do
    let t ← Target.of (← NegShow.ask (← ask k) NegFind.findCmd)
    return match ← NegFind.confirms? (← d.claim t (← t.known)) with
      | none => "accepted"
      | some .refused => "refused"
      | some w => s!"{repr w}"
  let by_ (f : Nat → Nat) : Direct := .no ns gs m { D with lines := D.lines.map fun l => match l.how with | .div d s => { l with how := .div (f d) s } | _ => l }
  let mut out := #[s!"divided by {D.lines.filterMap fun l => match l.how with | .div d _ => some d | _ => none}"]
  for (what, k, d) in [("its own request", 1, d), ("nothing left over", 0, d), ("another rest", 2, d), ("divided by 1000", 1, by_ (· / 2)), ("divided by 4000", 1, by_ (· * 2)), ("divided by 0", 1, by_ fun _ => 0),
      ("without the first division", 1, .no ns gs m { D with lines := D.lines.tail })] do
    out := out.push s!"{what}: {← verdict k d}"
  logInfo ("\n".intercalate out.toList)

/-- info: 'Cleap.Bridge.M174Divide.gap_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms gap_iff

/-- info: 'Cleap.Bridge.M174Divide.sol_tight' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms sol_tight

/-- info: 'Cleap.Bridge.M174Divide.tight_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tight_scale

/-- info: 'Cleap.Bridge.M174Divide.tight_rename' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms tight_rename

/-- info: 'Cleap.Bridge.M174Divide.look_plain' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms look_plain

end Cleap.Tests.M174Tests
