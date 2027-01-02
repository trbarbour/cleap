import Cleap.Bridge.M121Long
import Cleap.Bridge.M176Written
import Lean.Server.References

/-!
# Cleap.Tests.M216Tests: what an editor gets from evidence, and what Lean walks for it, by where its lines break (step M216)

doc/TASK-LEAN-AFTER-1635.md M216; doc/reports/REPORT-M216.md. After each check Lean's server collects the names in a file, for *find uses*. It counts the column of each by walking from the start of the line. So evidence on one long line has it walk the same text again for each name. Here the walk is counted, not timed, and the notes are the same.
-/

open Cleap.Bridge
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M121Long (baked)
open Lean Meta Elab Command

namespace Cleap.Tests.M216Tests

/-- Evidence as text, with `between` after the comma behind each line of it. -/
def written (between : String) (D : Derivation) : String :=
  let src : M23Round.Src → String | .row i => s!"(.row {i})" | .line i => s!"(.line {i})" | .unknown i => s!"(.unknown {i})"
  let how : M23Round.Rule → String
    | .sum ps => s!".sum [{", ".intercalate (ps.map fun (m, s) => s!"({m}, {((src s).drop 1).dropEnd 1})")}]"
    | .div d s => s!".div {d} {src s}"
  s!"(.guards ⟨[{s!",{between}".intercalate (D.lines.map fun l => s!"⟨{how l.how}, ({l.says.1}, {l.says.2})⟩")}], {((src D.last).drop 1).dropEnd 1}⟩)"

/-- The same syntax, but not as the user's own. Hovers look at its place, and Lean's search for names passes over it. -/
def hidden (stx : Syntax) : Syntax :=
  let hide : SourceInfo → SourceInfo | .original _ a _ b => .synthetic a b true | i => i
  stx.rewriteBottomUp fun
    | .node i k args => .node (hide i) k args
    | .atom i v => .atom (hide i) v
    | .ident i r n p => .ident (hide i) r n p
    | .missing => .missing

/-- One note: place, term and definition. -/
def noted : InfoTree → Option (Option Syntax.Range × Expr × Name)
  | .context _ t => noted t
  | .node (.ofTermInfo i) _ => some (i.stx.getRange?, i.expr, i.elaborator)
  | _ => none

/-- What the reader notes, as place, term and definition, and the names that Lean's server finds, as name and place in the text. Last, how many characters it walks to count their columns. -/
def seen (source : String) (as : Syntax → Syntax := id) : CommandElabM (Array (Option Syntax.Range × Expr × Name) × Array (String × Syntax.Range) × Nat) := do
  let w ← ofExcept (Parser.runParserCategory (← getEnv) `term source)
  let s ← get
  modifyInfoState fun i => { i with trees := {}, enabled := true }
  discard <| liftTermElabM (M176Written.elabEvidence ⟨as w⟩)
  let trees := (← getInfoState).trees.toArray
  set s
  let notes := trees.filterMap noted
  let text := FileMap.ofString source
  let ctx : CommandContextInfo := { env := ← getEnv, fileMap := text, options := {}, currNamespace := .anonymous, openDecls := [], mctx := {}, ngen := {} }
  let found := Server.findReferences text (trees.map (.context (.commandCtx ctx)))
  let names := found.filterMap fun r => match r.ident with | .const _ n => some (n, text.lspRangeToUtf8Range r.range) | _ => none
  return (notes, names, found.foldl (fun n r => n + r.range.start.character + r.range.end.character) 0)

/-- Whether a line break after each line of evidence leaves the notes, and the names with their places, as they are. And how far Lean walks in each. -/
elab "#walked " days:num : command => do
  let D := baked 12 ((List.range days.getNat).map fun _ => 4) 48
  let one := written " " D
  let (notes, names, walked) ← seen one
  let (notes', names', walked') ← seen (written "\n" D)
  unless notes.size > names.size && notes == notes' do throwError "other notes"
  unless names.size > 0 && names == names' do throwError "other names"
  -- Two controls: another number has to give other notes, and hidden syntax the same notes without names.
  let (other, _) ← seen (written " " (baked 12 ((List.range days.getNat).map fun _ => 4) 49))
  if other == notes then throwError "a changed number isn't seen"
  let (still, left, _) ← seen one hidden
  unless still == notes && left.size == 0 do throwError "hidden syntax: {still.size} notes, {left.size} names"
  logInfo m!"{one.length} characters, {notes.size} notes, {names.size} names, the same. Lean walks {walked} characters on one line, and {walked'} on {D.lines.length}"

/-- info: 804 characters, 317 notes, 46 names, the same. Lean walks 37002 characters on one line, and 3609 on 11 -/
#guard_msgs in
#walked 10
/-- info: 2174 characters, 806 notes, 86 names, the same. Lean walks 199612 characters on one line, and 10499 on 21 -/
#guard_msgs in
#walked 20
/-- info: 6713 characters, 2386 notes, 166 names, the same. Lean walks 1263428 characters on one line, and 35075 on 41 -/
#guard_msgs in
#walked 40

end Cleap.Tests.M216Tests
