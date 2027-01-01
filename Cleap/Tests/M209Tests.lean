import Cleap.Bridge.M198Client
import Cleap.Bridge.M209Memo
import Cleap.Bridge.NegFind

/-!
# Cleap.Tests.M209Tests: repeated questions are looked up, and nothing else is (step M209)

doc/TASK-LEAN-AFTER-1570.md M209; doc/reports/REPORT-M209.md. `scripts/m209` compares both searches on step M198's requests.
-/

open Cleap.Bridge
open Cleap.Bridge.NegTable Cleap.Bridge.M198Client Cleap.Bridge.M209Memo
open Cleap.Bridge.LeastPoint (Con)
open Cleap.Bridge.M92Joint (Limits)
open Cleap.Bridge.M167Seek (Question)
open Cleap.Bridge.NegFind (commandLimits)

namespace Cleap.Tests.M209Tests

/-! ## A key with a part left out -/

/-- One unknown, the input itself, which has to be 5 or more. Today it is 3. -/
def base : Question := ⟨1, [⟨1, [-1], 5⟩], 3, .atLeast⟩

def ending (q : Question) (lim : Limits) (range : Option Nat) : String := match M198Seek.ask q lim range with
  | .ok (.no _) => "nothing there"
  | .ok (.yes y) => s!"a number, {(q.plan y).distance} away"
  | .error _ => "stopped"

/-- Limits that stop almost everything. -/
def tiny : Limits := { commandLimits with caps := { commandLimits.caps with table := 1 } }

/-! **Each part of the key matters**: one part is changed, and the answer is another one. The rows have the alternative and the requested value in them. -/
/-- info: ["nothing there", "a number, 1 away", "a number, 1 away", "a number, 2 away", "stopped"] -/
#guard_msgs in
#eval [ending base commandLimits (some 1), ending { base with rows := [⟨1, [-1], 4⟩] } commandLimits (some 1), ending { base with today := 4 } commandLimits (some 1), ending base commandLimits (some 2), ending base tiny (some 1)]
/-- info: ["a number, 2 away", "nothing there"] -/
#guard_msgs in
#eval [ending base commandLimits none, ending { base with side := .atMost } commandLimits none]

/-- **A memo for another direction doesn't fit**, nor one for other limits. The compiler refuses it. -/
example (m : Memo base commandLimits) : True := by
  fail_if_success have : Memo { base with side := .atMost } commandLimits := m
  fail_if_success have : Memo { base with today := 4 } commandLimits := m
  fail_if_success have : Memo { base with rows := [⟨1, [-1], 4⟩] } commandLimits := m
  fail_if_success have : Memo base tiny := m
  have : Memo base commandLimits := m
  trivial

/-- **A wrong answer can't be put in**: whoever has a memo with this entry has a proof that it is the search's. -/
theorem only_true {q : Question} {lim : Limits} (m : Memo q lim) {range : Option Nat} {r : Except M194Words.Stops M194Stops.Answer} (h : (range, r) ∈ m.entries) : r = M198Seek.ask q lim range := m.valid _ h

/-! ## Looking up -/

/-- The first question is searched, the second one looked up, and another range is searched. -/
def three : List Nat :=
  let (_, m) := (Memo.none (q := base) (lim := commandLimits)).ask (some 1)
  let (_, n) := m.ask (some 1)
  let (_, k) := n.ask (some 2)
  [m.entries.length, n.entries.length, k.entries.length]

/-- info: [1, 1, 2] -/
#guard_msgs in
#eval three

section Replies

open Lean Meta Elab Command

/-- For both directions of input `x`: the questions, the searches with a memo, and whether everything that the two searches report is the same. -/
def both (e : TermElabM Term) (x : Name) : TermElabM Unit := do
  let a ← NegShow.ask (← e)
  let some r ← M198Seek.request? a (← NegFind.Change.named a x) | logInfo "not read"
  let one (side : M98Source.Side) : MetaM String := do
    let s ← M198Seek.seek (r.questions side) commandLimits
    let (t, made) ← seek (r.questions side) commandLimits
    let all (s : M198Seek.Sought) := s!"{repr (s.parts.map (·.asked))} {repr (s.parts.map (·.why))} {repr s.proposal}"
    return s!"{(s.parts.map (·.asked.length)).sum} questions, {made} searches, {if all s = all t then "the same" else "DIFFERENT"}"
  logInfo s!"more: {← one .atLeast}\nless: {← one .atMost}"

/-! **Two alternatives that stop are asked again** once the third one has a number, and five of the questions are repeats. -/
/--
info: more: 3 questions, 3 searches, the same
less: 18 questions, 13 searches, the same
-/
#guard_msgs in
run_elab both `(twoStops.replyAny (Request.any (twoStops.input 6)) ⟨0, defaultSchedule, 2⟩) `need

/-! With one alternative there is no second time. -/
/--
info: more: 1 questions, 1 searches, the same
less: 3 questions, 3 searches, the same
-/
#guard_msgs in
run_elab both `(farFirst.replyAny (Request.any (farFirst.input 8)) ⟨0, defaultSchedule, 2⟩) `need

/-! An alternative that isn't read has no memo. -/
/--
info: more: 1 questions, 1 searches, the same
less: 5 questions, 5 searches, the same
-/
#guard_msgs in
run_elab both `(unread.replyAny (Request.any (unread.input 6)) ⟨0, defaultSchedule, 2⟩) `need

end Replies

/-! ## Axioms -/

/-- info: 'Cleap.Bridge.M209Memo.Memo.ask_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Memo.ask_same
/-- info: 'Cleap.Bridge.M209Memo.one_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms one_same
/-- info: 'Cleap.Tests.M209Tests.only_true' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms only_true

end Cleap.Tests.M209Tests
