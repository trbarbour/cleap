import Cleap.Bridge.M189Retry
import Cleap.Bridge.M180Client
import Cleap.Bridge.M189Client

/-!
# Cleap.Tests.M189Tests: the second search inside the search for a change of an input (steps M189 and M189A)

doc/TASK-LEAN-AFTER-1440.md M189; doc/reports/REPORT-M189.md, doc/reports/REPORT-M189A.md. The replies are computed again in each build. `scripts/m189` has 1,044 lines more, judged without Lean.
-/

open Lean Meta Elab Command
open Cleap.Bridge
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.NegTable Cleap.Bridge.M180Client

namespace Cleap.Tests.M189Tests

/-- The command's line about input `x`, after the line without the second search if that is another one. The copy with the command's finder has to say what the command says. -/
def line (e : TermElabM Term) (x : Name) (lim : M92Joint.Limits := NegFind.commandLimits) : TermElabM Unit := do
  let a ← NegShow.ask (← e)
  let i ← NegFind.Change.named a x
  let text (c : Option M180Seek.Changed) := (c.map (·.text (toString x))).getD "not read"
  let now := text (← M180Seek.change a i lim)
  unless text (← M189Retry.change M189Retry.retry a i lim) = now do throwError "the copy says something else"
  let before := text (← M189Retry.change M189Retry.plain a i lim)
  logInfo (if before = now then m!"both: {now}" else m!"before: {before}\nnow: {now}")

/-! ## The six lines of step M182A, section 2: the same number, now proved the nearest -/

/--
info: before: need: whether more helps is undecided, since alternative 1 of 2 is open (the fast search reached one of its own limits); 2 less is enough (3), by alternative 2 of 2; whether a smaller change is enough is undecided, since alternative 1 of 2 is open (the fast search reached one of its own limits)
now: need: exactly 2 less is enough (3), by alternative 2 of 2
-/
#guard_msgs in
run_elab line `(late.replyAny (Request.any (late.input 5)) run) `need
/--
info: before: need: whether more helps is undecided, since alternative 1 of 2 is open (the fast search reached one of its own limits); 1 less is enough (3), by alternative 2 of 2; whether a smaller change is enough is undecided, since alternative 1 of 2 is open (the fast search reached one of its own limits)
now: need: exactly 1 less is enough (3), by alternative 2 of 2
-/
#guard_msgs in
run_elab line `(late.replyAny (Request.any (late.input 4)) run) `need
/--
info: before: need: whether more helps is undecided, since alternative 2 of 2 is open (the fast search reached one of its own limits); 2 less is enough (3), by alternative 1 of 2; whether a smaller change is enough is undecided, since alternative 2 of 2 is open (the fast search reached one of its own limits)
now: need: exactly 2 less is enough (3), by alternative 1 of 2
-/
#guard_msgs in
run_elab line `(lateLast.replyAny (Request.any (lateLast.input 5)) run) `need
/--
info: before: need: whether more helps is undecided, since alternative 2 of 2 is open (the fast search reached one of its own limits); 1 less is enough (3), by alternative 1 of 2; whether a smaller change is enough is undecided, since alternative 2 of 2 is open (the fast search reached one of its own limits)
now: need: exactly 1 less is enough (3), by alternative 1 of 2
-/
#guard_msgs in
run_elab line `(lateLast.replyAny (Request.any (lateLast.input 4)) run) `need
/--
info: before: need: 4 more is enough (9), by alternative 2 of 2; whether a smaller change is enough is undecided, since alternative 1 of 2 is open (the fast search reached one of its own limits); whether less helps is undecided, since alternative 1 of 2 is open (the fast search reached one of its own limits)
now: need: exactly 4 more is enough (9), by alternative 2 of 2
-/
#guard_msgs in
run_elab line `(alone.replyAny (Request.any (alone.input 5)) run) `need
/--
info: before: need: 5 more is enough (9), by alternative 2 of 2; whether a smaller change is enough is undecided, since alternative 1 of 2 is open (the fast search reached one of its own limits); whether less helps is undecided, since alternative 1 of 2 is open (the fast search reached one of its own limits)
now: need: exactly 5 more is enough (9), by alternative 2 of 2
-/
#guard_msgs in
run_elab line `(alone.replyAny (Request.any (alone.input 4)) run) `need

/-! ## Where nothing changes

The trap is behind the nearest number; and there is no trap. -/

/-- info: both: need: exactly 2 less is enough (3), by alternative 2 of 2 -/
#guard_msgs in
run_elab line `(behind.replyAny (Request.any (behind.input 5)) run) `need
/-- info: both: most: exactly 1 more is enough (3), by alternative 1 of 2 -/
#guard_msgs in
run_elab line `(ride.replyAny (Request.any (ride.input 9 2)) run) `most

/-! **The first search uses up its steps.** Then the second one doesn't run, and the line stays as it is. No choice of parts comes to 3,489, so 3 is the nearest number, and neither search can prove it. -/

/-- info: both: need: whether more helps is undecided, since alternative 1 of 2 is open (the fast search reached one of its own limits); 2 less is enough (3), by alternative 2 of 2; whether a smaller change is enough is undecided, since alternative 1 of 2 is open (the fast search reached one of its own limits) -/
#guard_msgs in
run_elab line `(M189Client.parts.replyAny (Request.any (M189Client.parts.input 5)) run) `need

/-! ## One search -/

/-- How it ends, as one letter. -/
def told : NegFind.Found → Char
  | .yes _ => 'y'
  | .no _ => 'n'
  | .stopped _ => '-'

/-- The first search alone, the command's search for a change, the search of the plain reply, and whether the first miss is one for a second search. -/
def ends (n : Nat) (gs : List Con) : String × Bool :=
  let lim := NegFind.commandLimits
  (String.ofList [told (M189Retry.plain n gs lim), told (M189Retry.retry n gs lim), told (M189Retry.whole n gs lim)], M182Retry.missed (M144Stops.look n gs lim ()).2)

/-- The trap of `late`. -/
def trap : List Con := [⟨1, [-200000000009, -1000000000015, 0], 1000000000000⟩, ⟨2, [9, -27, 1], -3⟩, ⟨3, [0, 0, -1], 1⟩, ⟨4, [-9, 27, 1], 0⟩]

/-- info: ("-nn", true) -/
#guard_msgs in #eval ends 3 trap

/-- The equation of `parts`. -/
def wide : List Con := [⟨1, [307, 918, 1684, 690, 865], -3489⟩, ⟨2, [-307, -918, -1684, -690, -865], 3489⟩]

/-- info: ("---", false) -/
#guard_msgs in #eval ends 5 wide

/-! ## Adverse controls

The checks are the command's, so a wrong finder can't bring a wrong line. One says "no" with a derivation of nothing. The other always brings the point where every unknown is 1. The kernel refuses it upwards. Downwards it is a point of the second alternative
by chance, and is said as that, but isn't called the nearest. -/

def liar : M189Retry.Finder := fun _ _ _ => .no ⟨[], .row 0⟩
def dreamer : M189Retry.Finder := fun n _ _ => .yes (List.replicate n 1)

/-- The line that a finder brings. -/
def by_ (f : M189Retry.Finder) (e : TermElabM Term) (x : Name) : TermElabM Unit := do
  let a ← NegShow.ask (← e)
  logInfo (((← M189Retry.change f a (← NegFind.Change.named a x) NegFind.commandLimits).map (·.text (toString x))).getD "not read")

/-- info: need: whether more helps is undecided, since the kernel refused what the fast search found, which is an error in the search; whether less helps is undecided, since the kernel refused what the fast search found, which is an error in the search -/
#guard_msgs in
run_elab by_ liar `(late.replyAny (Request.any (late.input 5)) run) `need
/-- info: need: whether more helps is undecided, since the kernel refused what the fast search found, which is an error in the search; 4 less is enough (1), by alternative 2 of 2; whether a smaller change is enough is undecided, since alternative 1 of 2 is open (the fast search reached one of its own limits) and alternative 2 of 2 is open (the fast search reached one of its own limits) -/
#guard_msgs in
run_elab by_ dreamer `(late.replyAny (Request.any (late.input 5)) run) `need

/-- **`Keeps` can fail**: a finder that answers nothing doesn't keep the command's answers. -/
example : ¬ M189Retry.Keeps M189Retry.plain fun _ _ _ => .stopped .limit := fun h => by
  have answered : told (M189Retry.plain 0 [⟨1, [], 1⟩] NegFind.commandLimits) = 'n' := by decide +kernel
  have same := h 0 [⟨1, [], 1⟩] NegFind.commandLimits
  generalize M189Retry.plain 0 [⟨1, [], 1⟩] NegFind.commandLimits = r at answered same
  cases r with
  | no D => cases same nofun
  | yes y => cases answered
  | stopped w => cases answered

/-! ## What the proofs rest on -/

/-- info: 'Cleap.Bridge.M189Retry.retry_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms M189Retry.retry_keeps
/-- info: 'Cleap.Bridge.M189Retry.one_retry' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms M189Retry.one_retry
/-- info: 'Cleap.Bridge.M182Retry.find_keeps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms M182Retry.find_keeps
/-- info: 'Cleap.Bridge.M189Retry.one_keeps' depends on axioms: [propext] -/
#guard_msgs in #print axioms M189Retry.one_keeps

end Cleap.Tests.M189Tests
