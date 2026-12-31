import Cleap.Bridge.M210Same

/-!
# Cleap.Tests.M210Tests: when the second search can't help, and when a smaller one finds more (step M210)

doc/reports/REPORT-M210.md.

* `chain`: a question that passes the test of `M210Same.quiet`, and what the theorem says of it.
* `fewer_finds`: **a smaller count of divisions can find what a larger one misses**, checked by the kernel. So a smaller second search is no worse copy of the first.
* `refuted`: the same with the command's own limits. The test passes, and the second search has an answer.
* Controls: what each condition of the test sees.
-/

namespace Cleap.Tests.M210Tests

open Cleap.Bridge Cleap.Bridge.LeastPoint Cleap.Bridge.M210Same

/-- `cs · y = t`. -/
def equal (cs : List Int) (t : Int) : List Con := [⟨1, cs, -t⟩, ⟨2, cs.map (- ·), t⟩]

abbrev lim : M92Joint.Limits := NegFind.commandLimits

/-- What the first search leaves in the way, and whether the test passes. -/
def tested (n : Nat) (gs : List Con) : Option Bool := match M174Divide.look n gs lim () with
  | (.stopped _, bs) => if M182Retry.missed bs then some (quiet gs lim bs) else none
  | _ => none

/-- The command's second search. -/
def second (n : Nat) (gs : List Con) : Option Bool := M161Last.says (M182Retry.again n gs lim)

/-- The second search's order and sums, with the first one's counts. -/
def long (n : Nat) (gs : List Con) : Option Bool := M161Last.says (M144Stops.foundOf (M175Order.runBy M182Retry.order n gs (M145Equal.wider lim 1024 1024)))

/-! ## The theorem at the command's limits -/

/-- The premises about the limits hold for the command's. -/
example {n : Nat} {gs : List Con} {why : NegFind.End} {bs : List M135Miss.Barrier} (h : M174Divide.look n gs lim () = (.stopped why, bs)) (q : quiet gs lim bs = true) :
    (M175Order.runBy M182Retry.order n gs (M145Equal.wider lim 1024 1024)).found.answers = false := quiet_only rfl rfl (by decide) rfl h q

/-- Step M189A's `drawn3`: five unknowns and one equation without a solution. Neither search ends, and only the counts could have made a difference. -/
def chain : List Con := equal [120, 1614, 369, 1920, 739] 3677

#guard tested 5 chain = some true
#guard second 5 chain = none
#guard long 5 chain = none

/-! ## A smaller search finds more -/

/-- `7x + 10y + 16z = 116` with two rounds, five facts and `d` divisions. -/
def tiny (d : Nat) : Option Bool := M161Last.says (M144Stops.foundOf (M92Joint.run 3 (equal [7, 10, 16] 116) { lim with rounds := 2, facts := 5, divisors := d }))

set_option maxRecDepth 100000 in
/-- **Five divisions find a solution, and six don't.** Every other limit is the same. -/
theorem fewer_finds : tiny 5 = some true ∧ tiny 6 = none := by decide +kernel

/-- **The same with the command's limits**: the test passes, and the second search finds a solution. So the test isn't a reason to skip it. -/
def refuted : List Con := equal [262, 1628, 1721, 1713, 1629, 1435] 21971

#guard tested 6 refuted = some true
#guard second 6 refuted = some true
#guard long 6 refuted = none

/-- It finds contradictions too, though every fact is a consequence of the same guards. -/
def band : List Con := [⟨1, [505, 597, 844], -2606⟩, ⟨2, [-505, -597, -844], 2600⟩, ⟨3, [0, 1, 1], -18⟩]

#guard tested 3 band = some true
#guard second 3 band = some false
#guard long 3 band = none

/-! ## What each condition sees -/

/-- Step M189's `trap0`: two easy guards behind a hard one. The order brings the answer, also without the smaller counts. -/
def behind : List Con := [⟨1, [-2514736117974, -9675740641045, 0], 74372677113966⟩, ⟨2, [13, -39, 1], -3⟩, ⟨3, [0, 0, -1], 1⟩, ⟨4, [-13, 39, 1], 0⟩]

#guard tested 3 behind = some false
#guard second 3 behind = some false
#guard long 3 behind = some false

/-- The order moves the easy guards to the front, and `settled` sees that. -/
example : settled M182Retry.order behind 1000 = false := by decide +kernel

/-- Where the guards ask for fewer divisions than are allowed, the first pass may end without a miss, and later passes have other facts. The test doesn't speak of that. -/
example : settled M182Retry.order (equal [7, 10, 16] 116) 1000 = false ∧ settled M182Retry.order (equal [7, 10, 16] 116) 6 = true := by decide +kernel

/-- A guard with a common divisor is another guard for the first search than for the second. -/
example : quiet (equal [2000, 4000] 6001) lim [] = false := by decide +kernel

/-- One refused sum, and the longer sums may help. -/
example : quiet chain lim [] = true ∧ quiet chain lim [.sum ⟨.bound 0, 129⟩] = false := by decide +kernel

/-- **A broken order**: one that forgets facts isn't let through, unless no divisor is tried on them. -/
example : settled (fun _ => []) chain 1000 = false ∧ settled (fun fs => fs.reverse) chain 1000 = false := by decide +kernel

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M210Same.quiet_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms quiet_only
/-- info: 'Cleap.Bridge.M210Same.find_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms find_same
/-- info: 'Cleap.Tests.M210Tests.fewer_finds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms fewer_finds

end Cleap.Tests.M210Tests
