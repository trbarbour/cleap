import Cleap.Bridge.M115Parts

/-!
# Cleap.Bridge.M131Route: step M103's proof, then step M115's mix, then the test (step M131, a study)

doc/TASK-LEAN-AFTER-1017.md, M131; doc/reports/REPORT-M131.md; doc/trace/M131.md. A reply needs to know that its inputs are total. This tries three ways in this order: a proof if every input is written as a number (`NegShow.Asked.settle?`), a proof for the
parts that are and a test for the rest (`M115Parts.mix?`), and the reply's own test. Where the first succeeds, the command does what it does today. **No table and no command uses this module.**

* `route`: which way an answer takes, with the settled answer and the proof that it is the same answer.
* `answerText`: the command's message by that way.
* `Leaves`: what the inputs are made of, as `M115Parts.parts` finds them.
-/

namespace Cleap.Bridge.M131Route

open Lean Meta Elab
open Cleap.Source (Val)
open Cleap.Bridge.NegTable

inductive Route where
  /-- Every input is written as a number: proved. -/
  | proof
  /-- Some parts are proved, the rest is tested. -/
  | mix
  /-- The reply's own test. -/
  | test
  deriving DecidableEq, Repr

def Route.text : Route → String
  | .proof => "proof" | .mix => "mix" | .test => "test"

/-- A way that fails, for whatever reason, isn't taken. -/
def attempt (a : NegShow.Asked) (find : NegShow.Asked → MetaM (Option (Expr × Expr))) : MetaM (Option (Expr × Expr)) :=
  tryCatchRuntimeEx (find a) fun _ => return none

/-- **The way of an answer**, and what `NegShow.Asked.text` takes for it. -/
def route (a : NegShow.Asked) : MetaM (Route × Option (Expr × Expr)) := do
  if let some s ← attempt a (·.settle?) then return (.proof, some s)
  if let some s ← attempt a M115Parts.mix? then return (.mix, some s)
  return (.test, none)

/-- What the command would show. -/
def answerText (e : Lean.Term) : TermElabM String := do
  let a ← NegShow.ask e
  a.text (← route a).2

/-! ## What the inputs are made of -/

structure Leaves where
  /-- Inputs: none for a query without public ones. -/
  inputs : Nat := 0
  /-- Leaves written as numbers, outside pairs and inside. -/
  numbers : Nat := 0
  inPairs : Nat := 0
  /-- Tested parts that are an unknown at their head, and the others. -/
  unknowns : Nat := 0
  others : Nat := 0
  deriving DecidableEq, Repr

/-- Of the parts that were found. -/
def leaves : Nat → Expr → MetaM Leaves
  | 0, _ => return {}
  | fuel + 1, ps => do
    if ps.isAppOf ``M115Parts.Parts.cons then
      let (l, r) := (← leaf false fuel ps.appFn!.appArg!, ← leaves fuel ps.appArg!)
      return { inputs := r.inputs + 1, numbers := l.numbers + r.numbers, inPairs := l.inPairs + r.inPairs, unknowns := l.unknowns + r.unknowns, others := l.others + r.others }
    if ps.isAppOf ``M115Parts.Parts.nil then return {}
    return { inputs := 1, others := 1 }
where
  leaf (paired : Bool) : Nat → Expr → MetaM Leaves
    | 0, _ => return { others := 1 }
    | fuel + 1, p => do
      if p.isAppOf ``M115Parts.Part.number then return if paired then { inPairs := 1 } else { numbers := 1 }
      if p.isAppOf ``M115Parts.Part.succ then return ← leaf paired fuel p.appArg!
      if p.isAppOf ``M115Parts.Part.pair then
        let (l, r) := (← leaf true fuel p.appFn!.appArg!, ← leaf true fuel p.appArg!)
        return { inPairs := l.inPairs + r.inPairs, unknowns := l.unknowns + r.unknowns, others := l.others + r.others }
      return if (← whnf p.appArg!).isAppOf ``Val.bot then { unknowns := 1 } else { others := 1 }

/-- Of an answer's inputs. -/
def leavesOf (a : NegShow.Asked) : MetaM Leaves := do
  leaves NegTableGen.readDepth (← M115Parts.parts NegTableGen.readDepth (← a.env)).parts

end Cleap.Bridge.M131Route
