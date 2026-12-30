import Cleap.Bridge.M159Confirm
import Cleap.Tests.M185Tests

/-!
# Cleap.Tests.M195Tests: the evidence reader of `#logic_neg_confirm`, where notation is redefined and where a part is computed (step M195)

doc/TASK-LEAN-AFTER-1440.md M195; doc/reports/REPORT-M195.md. Step M185 looked at `written%` before `#logic_neg_confirm` used its reader. Here its cases of redefined notation come again for the landed command, with `scoped` redefinitions, and so do its partly computed ones.
**The comparison is with Lean's own elaboration**: `#m176_before` leaves all evidence to it.
-/

open Cleap.Bridge
open Cleap.Bridge.M19Cert
open Cleap.Bridge.M98Client
open Cleap.Bridge.NegTable
open Cleap.Tests.M185Tests (compare read request boxesBy again lists row)
open Cleap.Meta (valueOrProof?)
open Lean Meta Elab Command

namespace Cleap.Tests.M195Tests

/-- What a command leaves: its messages without its name, the statement, the axioms and the evidence in the proof. A refusal has to leave nothing. -/
def left (cmd : String) (stx : Syntax) : CommandElabM (String × Option (Expr × Option Expr) × List Name) := do
  let s ← get
  modify fun s => { s with messages := {} }
  let count (env : Environment) : Nat := env.constants.map₂.foldl (fun n _ _ => n + 1) 0
  withScope (fun s => { s with opts := Elab.async.set s.opts false }) do elabCommand stx
  let said := "\n".intercalate (← (← get).messages.toList.mapM fun m => return (← m.data.toString).replace cmd "#")
  let env ← getEnv
  let name := `Cleap.Bridge.M98Client.boxes ++ `m195
  let out ← match env.find? name with
    | some i => pure (said, some (i.type, valueOrProof? i), (← liftCoreM (collectAxioms name)).toList.mergeSort (·.toString ≤ ·.toString))
    | none => do
      unless count env == count s.env do throwError "something is left behind"
      pure (said, none, [])
  set s
  return out

/-- `w` elaborated by Lean and by the reader has to be the same term, and has to leave the same from `#m176_before` and `#logic_neg_confirm`. It says who elaborated it for the latter, and the verdict. -/
def both (w : Term) : CommandElabM String := do
  discard <| compare w
  let ans ← read request
  let before ← left "#m176_before" (← `(#m176_before $ans by $w as $(mkIdent `m195)))
  let now ← left "#logic_neg_confirm" (← `(#logic_neg_confirm $ans by $w as $(mkIdent `m195)))
  unless before == now do throwError "not the same:\n{before.1}\n{now.1}"
  -- Evidence that Lean refuses to elaborate is left to it.
  let s ← get
  let isRead ← try pure (← liftTermElabM (M176Written.read? w)).isSome catch _ => pure false
  set s
  let reader := if isRead then "read" else "left to Lean"
  return s!"{reader}, {if now.2.1.isSome then s!"accepted by {now.2.2}" else (now.1.splitOn "\n").head!}"

elab "#both " w:term:max : command => do logInfo (← both w)

/-- Several texts with the same answer. -/
def all (texts : List String) : CommandElabM Unit := do
  let said ← texts.mapM fun t => do try both (← read t) catch e => throwError "{t}\n{e.toMessageData}"
  logInfo m!"{texts.length}: {said.eraseDups}"

/-- info: 1: [read, accepted by [Quot.sound, propext]] -/
#guard_msgs in
run_cmd all [boxesBy]

/-! ## Notation that is redefined in a scope

`Backwards` makes a list of three mean its reverse, and `Seven` lets `0x7` be 1. Neither has an effect until its namespace is opened. -/

def backwards : String := boxesBy (first := "([-1, 1, 1], 1)")
def seven : String := boxesBy (first := "([1, 1, -1], 0x7)")

namespace Backwards
scoped macro_rules | `([$x, $y, $z]) => `(List.cons $z [$y, $x])
/- In the namespace itself it has its effect. -/
/-- info: 1: [left to Lean, accepted by [Quot.sound, propext]] -/
#guard_msgs in
run_cmd all [backwards]
end Backwards

namespace Seven
scoped macro_rules | `(0x7) => `(1)
end Seven

/- **Closed**: the evidence is read, and means what it means to Lean. -/
/-- info: 1: [read, accepted by [Quot.sound, propext]] -/
#guard_msgs in
run_cmd all [boxesBy]
/-- info: 1: [read, #: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 1] -/
#guard_msgs in
run_cmd all [backwards]
/-- info: 1: [read, #: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 1] -/
#guard_msgs in
run_cmd all [seven]

section
open Backwards
/- **Opened**: it is left to Lean, also where the redefined notation gives the evidence no other meaning. -/
/-- info: 1: [left to Lean, accepted by [Quot.sound, propext]] -/
#guard_msgs in
run_cmd all [backwards]
/-- info: 1: [left to Lean, #: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 1] -/
#guard_msgs in
run_cmd all [boxesBy]
/-- info: 2: [left to Lean, accepted by [Quot.sound, propext]] -/
#guard_msgs in
run_cmd all [boxesBy (first := "([0 - 1, 1, 1], 1)"), boxesBy (first := "([-1, 1, 1], 1)") (last := "([0, 0, 1 - 1], 1)")]
end

/- For one command. -/
/-- info: 3: [left to Lean, accepted by [Quot.sound, propext]] -/
#guard_msgs in
open Seven in
run_cmd all [seven, boxesBy (first := "([1, 0x7, -1], 0x7)"), boxesBy (first := "([1, 2 - 1, -1], 0x7)")]

/- **Closed again**, and the evidence is read. -/
/-- info: 1: [read, accepted by [Quot.sound, propext]] -/
#guard_msgs in
run_cmd all [boxesBy]
/-- info: 1: [read, #: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 1] -/
#guard_msgs in
run_cmd all [seven]

/-! ## Each kind of notation, in a namespace and local

A rule that never applies is enough for the evidence to be left to Lean, so the answer is known: Lean's own. -/

/-- With the rule `rule` in a namespace: closed, opened, and closed again. Then as a local rule. -/
def scopes (rule : String) : CommandElabM (List String) := do
  let s ← get
  let command (text : String) : CommandElabM Unit := do
    elabCommand (← ofExcept (Parser.runParserCategory (← getEnv) `command text))
    if (← get).messages.hasErrors then throwError "{text}\n{← (← get).messages.toList.mapM (·.data.toString)}"
  let w ← read boxesBy
  command "namespace Trial"
  command ("scoped " ++ rule)
  let inside ← both w
  command "end Trial"
  let closed ← both w
  command "section"
  command "open Trial"
  let opened ← both w
  command "end"
  let again ← both w
  command "section"
  command ("local " ++ rule)
  let isLocal ← both w
  command "end"
  let after ← both w
  set s
  return [inside, closed, opened, again, isLocal, after].map fun t => (t.splitOn ",").head!

/-- info: 9 rules: [[left to Lean, read, left to Lean, read, left to Lean, read]] -/
#guard_msgs in
run_cmd do
  let said ← ["macro_rules | `([$_, 77]) => `(none)", "macro_rules | `(%[$_, 77 | $k]) => `($k)", "macro_rules | `(($_, 77)) => `(none)", "macro_rules | `((77)) => `(none)", "macro_rules | `(77) => `(none)",
    "macro_rules | `(-77) => `(none)", "elab_rules : term | `(⟨$_, $_, $_⟩) => throwUnsupportedSyntax", "elab_rules : term | `(.none $_ $_ $_) => throwUnsupportedSyntax", "elab_rules : term | `(.none) => throwUnsupportedSyntax"].mapM scopes
  logInfo m!"{said.length} rules: {said.eraseDups}"

/-! ## Notation that is added

With a second meaning for `[…, …, …]` or `-…` Lean tries both, and takes the one that fits. The parser doesn't give the reader a plain list then, so it leaves the evidence to Lean. -/

section
local syntax (name := three) "[" term ", " term ", " term "]" : term
@[local macro three] meta def threeRule : Macro := fun _ => `("three")
/-- info: 1: [left to Lean, accepted by [Quot.sound, propext]] -/
#guard_msgs in
run_cmd all [boxesBy]
end

section
local prefix:75 "-" => String.length
/-- info: 1: [left to Lean, accepted by [Quot.sound, propext]] -/
#guard_msgs in
run_cmd all [boxesBy]
end

/-! ## An instance in a scope

The reader has Lean elaborate each number, so it needs no rule for this. -/

namespace Two
scoped instance : OfNat Int 7 := ⟨1⟩
end Two
/-- info: 1: [read, #: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 1] -/
#guard_msgs in
run_cmd all [boxesBy (first := "([1, 1, -1], 7)")]
/-- info: 1: [read, accepted by [Quot.sound, propext]] -/
#guard_msgs in
open Two in
run_cmd all [boxesBy (first := "([1, 1, -1], 7)")]

/-! ## A computed part among written ones

First, in the middle and last, in short evidence and in evidence with 33 and 41 lines, which Lean builds in parts. -/

/-- info: 8: [left to Lean, accepted by [Quot.sound, propext]] -/
#guard_msgs in
run_cmd all [boxesBy (first := "([2 - 1, 1, -1], 1)"), boxesBy (first := "([1, id 1, -1], 1)"), boxesBy (first := "([1, 1, -1], 3 - 2)"), boxesBy (last := "([0, 0, 0 * 5], 1)"), boxesBy (last := "(List.replicate 3 0, 1)"),
  (boxesBy).replace "(.row 1)" "(.row (0 + 1))", (boxesBy).replace ".line 1⟩)" ".line (2 - 1)⟩)", (boxesBy).replace "(1, .row 2)" "(1, id (.row 2))"]
/-- info: 8: [read, accepted by [Quot.sound, propext], left to Lean, accepted by [Quot.sound, propext]] -/
#guard_msgs in
run_cmd all <| [31, 39].flatMap fun n => [boxesBy (more := again n), boxesBy (more := again n) (first := "([2 - 1, 1, -1], 1)"), boxesBy (more := again (n - 1) ++ ", ⟨.div 2000 (.row 1), ([1, 1, -1], 2 - 1)⟩"),
  boxesBy (more := again (n / 2) ++ ", ⟨.div 2000 (.row 1), ([1, 1, 0 - 1], 1)⟩" ++ again (n / 2))]
/- Wrong evidence with a computed part. -/
/--
info: 2: [left to Lean, #: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 1,
 read, #: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 1]
-/
#guard_msgs in
run_cmd all [boxesBy (first := "([1, 1, -1], 1 + 1)"), boxesBy (first := "([1, 1, -1], 2)")]
/- A computed part under redefined notation, where Lean's reading of the rest matters. -/
section
open Backwards
/-- info: 2: [left to Lean, accepted by [Quot.sound, propext]] -/
#guard_msgs in
run_cmd all [boxesBy (first := "([0 - 1, 1, 1], 1)") (more := again 0), boxesBy (first := "([-1, 1, 1], 2 - 1)")]
end

end Cleap.Tests.M195Tests
