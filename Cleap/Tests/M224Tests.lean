import Cleap.Bridge.M127Boundary
import Cleap.Bridge.M224Reason
import Cleap.Tests.M215Tests

/-!
# Cleap.Tests.M224Tests: the reason of a refusal, worked out from data (step M224)

doc/TASK-LEAN-AFTER-1702.md M224; doc/reports/REPORT-M224.md. `refusalOf_eq` proves that the compiled program computes the command's refusal, if what was read is the request and its evidence. Here is the reading. `#both` compares the reason from data with today's, and fails where the data isn't read, so nothing here falls back unseen.
-/

open Cleap.Source (Val)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M121Client Cleap.Bridge.M98Client
open Cleap.Bridge.M121Long (baked)
open Cleap.Bridge.M224Data
open Cleap.Tests.M166Tests Cleap.Tests.M203Tests Cleap.Tests.M203ATests Cleap.Tests.M206Tests Cleap.Tests.M215Tests
open Lean Meta Elab Command

namespace Cleap.Tests.M224Tests

/-- The reason from data, which has to be there, and today's. The evidence is reduced to constructors first, with more depth, so that a function may make it. Both readings have Lean's ordinary depth. -/
def both (ans ev : Term) : TermElabM String := do
  let r ← M19Confirm.readAsked ans
  let w ← M176Written.elabByLean ev
  let w ← M107Read.deeper (withTransparency .all (NegShow.normal NegTableGen.readDepth w))
  let text : Option M19Cert.Refusal → String := fun | some why => why.text | none => "nothing is wrong"
  let ours := text (← quick? r.tbl r.ρ r.body (r.point?.map (·.1)) w)
  let some _ ← bodyOf r.body | throwError "the query isn't read"
  match ← M19Confirm.readReason r w with
  | .ok theirs => if text theirs == ours then return ours else throwError "today: {text theirs}\nfrom data: {ours}"
  | .error _ => return s!"today it can't be read; from data: {ours}"

elab "#both " ans:term:max ws:("|" term)+ : command => do
  logInfo ("\n".intercalate (← ws.raw.toList.mapM fun w => liftTermElabM (both ans ⟨w[1]⟩)))

/-! ## Every kind of reason -/

/--
info: nothing is wrong
line 0 is the first that doesn't follow: what follows is another row: [-1, 0, 0, 0, 0, 0, 0, 0, 0, 0] with the constant 4
line 15 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, -1, 0, 0, 0, 0] with the constant 4
line 20 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] with the constant 1
line 15 is the first that doesn't follow: it uses row 40, and the request has no such row
line 15 is the first that doesn't follow: it uses line 15, which isn't an earlier line
line 16 is the first that doesn't follow: it uses line 99, which isn't an earlier line
line 15 is the first that doesn't follow: it uses unknown 10, and the request has no such unknown
line 15 is the first that doesn't follow: it divides by zero
line 15 is the first that doesn't follow: the multiplier -1 is negative
line 3 is the first that doesn't follow: the divisor doesn't divide -12, the coefficient of unknown 0
line 2 is the first that doesn't follow: what follows is another row: [0, 0, -1, 0, 0, 0, 0, 0, 0, 0] with the constant 6
every line follows, and the end isn't a contradiction: unknown 3 has the coefficient -1 there, so a large number satisfies the row
every line follows, and the end isn't a contradiction: it uses line 16, which isn't an earlier line
every line follows, and the end isn't a contradiction: unknown 2 has the coefficient -12 there, so a large number satisfies the row
every line follows, and the end isn't a contradiction: unknown 3 has the coefficient -1 there, so a large number satisfies the row
every line follows, and the end isn't a contradiction: unknown 9 has the coefficient -1 there, so a large number satisfies the row
-/
#guard_msgs in
#both (bakery.replyAny (Request.any (bakery.input 48)) runBakery) | (.guards twentyOne) | (.guards (saying 0 (at_ 10 4 (-1), 5) twentyOne)) | (.guards (saying 15 (at_ 10 5 (-1), 5) twentyOne)) | (.guards (saying 20 (at_ 10 5 (-1), 5) twentyOne))
  | (.guards (by' 15 (.div 1 (.row 40)))) | (.guards (by' 15 (.div 1 (.line 15)))) | (.guards (by' 16 (.div 1 (.line 99)))) | (.guards (by' 15 (.div 1 (.unknown 10)))) | (.guards (by' 15 (.div 0 (.row 0))))
  | (.guards (by' 15 (.sum [(-1, .line 5)]))) | (.guards (by' 3 (.div 7 (.row 0)))) | (.guards (saying 2 ([1], 0) twentyOne)) | (.guards (cut 15 (.line 3))) | (.guards (cut 16 (.line 16))) | (.guards (cut 0 (.row 2))) | (.guards (cut 0 (.unknown 3))) | (.guards (cut 11 (.line 9)))

/-! ## One value, whose equation adds rows -/

/--
info: nothing is wrong
line 0 is the first that doesn't follow: it uses row 7, and the request has no such row
line 0 is the first that doesn't follow: it uses row 99, and the request has no such row
line 0 is the first that doesn't follow: it uses row 5, and the request has no such row
-/
#guard_msgs in
#both (twice.reply (Request.make (twice.input 13) (.ofNat 6)) runTwice) | (.value ⟨[⟨.sum [(1, .row 5), (1, .row 3)], ([0, 0, 0], 8)⟩], .line 0⟩) | (.value ⟨[⟨.sum [(1, .row 7), (1, .row 3)], ([0, 0, 0], 8)⟩], .line 0⟩)
  | (.value ⟨[⟨.sum [(1, .row 99), (1, .row 3)], ([0, 0, 0], 8)⟩], .line 0⟩) | (.guards ⟨[⟨.sum [(1, .row 5), (1, .row 3)], ([0, 0, 0], 8)⟩], .line 0⟩)

/-! ## The command

The same words as before step M224A for evidence as a user writes it, and for evidence that is a function's result, which isn't data and is read by reduction as before. -/

/-- The messages of both commands without their names, the theorem and its axioms. The state is put back. -/
def said (cmd : String) (stx : Syntax) (thm : Name) : CommandElabM (List String × Option Expr × List Name) := do
  let s ← get
  modify fun s => { s with messages := {} }
  elabCommand stx
  let messages ← (← get).messages.toList.mapM fun m => return (← m.data.toString).replace cmd "#"
  let info? := (← getEnv).find? thm
  let axioms ← if info?.isSome then liftCoreM (collectAxioms thm) else pure #[]
  set s
  return (messages, info?.map (·.type), axioms.toList.mergeSort (·.toString ≤ ·.toString))

/-- Fails if one of them says something else or proves something else. -/
elab "#commands " q:ident ans:term:max ws:("|" term)+ : command => do
  let query ← liftCoreM (realizeGlobalConstNoOverload (mkIdentFrom q (q.getId ++ `negQuery)))
  let t := mkIdent `t224
  let out ← ws.raw.toList.mapM fun w => do
    let w : Term := ⟨w[1]⟩
    let w ← `(($w))
    let a ← said "#logic_neg_confirm" (← `(command| #logic_neg_confirm $ans:term by $w:term as $t)) (query.getPrefix ++ `t224)
    let b ← said "#m224_before" (← `(command| #m224_before $ans:term by $w:term as $t)) (query.getPrefix ++ `t224)
    unless a.1 == b.1 && a.2.1 == b.2.1 && a.2.2 == b.2.2 && !a.1.isEmpty do throwError "{a.1}\n{b.1}"
    return if a.2.1.isSome then s!"accepted, by {b.2.2}" else ((b.1[0]?.getD "").splitOn "\nOther evidence").head!
  logInfo ("\n".intercalate out)

/--
info: accepted, by [Quot.sound, propext]
#: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [-2, 0, 0] with the constant 20
#: this evidence is refused: line 0 is the first that doesn't follow: it uses row 7, and the request has no such row
#: this evidence is refused: 7 rows need a multiplier each, and there are 2
-/
#guard_msgs in
#commands twice (twice.reply (Request.make (twice.input 13) (.ofNat 6)) runTwice) | (.value ⟨[⟨.sum [(1, .row 5), (1, .row 3)], ([0, 0, 0], 8)⟩], .line 0⟩) | (.value ⟨[⟨.sum [(1, .row 6), (1, .row 3)], ([0, 0, 0], 8)⟩], .line 0⟩)
  | (.value ⟨[⟨.sum [(1, .row 7), (1, .row 3)], ([0, 0, 0], 8)⟩], .line 0⟩) | (.sum [1, 1])

/--
info: accepted, by [Quot.sound, propext]
#: this evidence is refused: line 15 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, -1, 0, 0, 0, 0] with the constant 4
#: this evidence is refused: it is about one value, and the request is about every value
#: this evidence is refused: every line follows, and the end isn't a contradiction: unknown 2 has the coefficient -12 there, so a large number satisfies the row
-/
#guard_msgs in
#commands bakery (bakery.replyAny (Request.any (bakery.input 48)) runBakery) | (.guards twentyOne) | (.guards (saying 15 (at_ 10 5 (-1), 5) twentyOne)) | (.value (baked 12 ten 48)) | (.guards ⟨[], .row 2⟩)

/-! ## Where reduction can't read the reason

Line 17 adds up 1,022 rows, and its constant is wrong. Reduction goes too deep there. The data is read, and the compiled program names the line. -/

/-- info: today it can't be read; from data: line 17 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] with the constant 0 -/
#guard_msgs in
#both (bakery.replyAny (Request.any (bakery.input 48)) runBakery) | (.guards (longAfter 1022 1))

/- So the command names it where the evidence is written out. Before step M224A it said that the reason can't be read. -/
elab "#written " ans:term:max "|" w:term : command => do
  let written ← liftTermElabM do
    let w ← M107Read.deeper (withTransparency .all (NegShow.normal NegTableGen.readDepth (← M176Written.elabByLean w)))
    addDecl (.defnDecl { name := `Cleap.Tests.M224Tests.long, levelParams := [], type := ← inferType w, value := w, hints := .abbrev, safety := .safe })
    return mkIdent `Cleap.Tests.M224Tests.long
  let (before, _) ← said "#m224_before" (← `(command| #m224_before $ans:term by $written:ident as $(mkIdent `t224))) `none
  let (now, _) ← said "#logic_neg_confirm" (← `(command| #logic_neg_confirm $ans:term by $written:ident as $(mkIdent `t224))) `none
  logInfo ("\n".intercalate ((before ++ now).map fun t => (t.splitOn "\n").head!))

/--
info: #: this evidence is refused, but the reason can't be read:
#: this evidence is refused: line 17 is the first that doesn't follow: what follows is another row: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0] with the constant 0
-/
#guard_msgs in
#written (bakery.replyAny (Request.any (bakery.input 48)) runBakery) | (.guards (longAfter 1022 1))

/-! ## Stops stay as they are

Nothing here is a rejection, so no reason comes from data alone. An interruption is thrown on, also out of the reading. -/

/- Too few heartbeats for the kernel; then enough for the kernel, and too few for either reading. -/
/--
info: #: The check stopped at the heartbeat limit. Whether this evidence is valid remains undecided.
(kernel) deterministic timeout, use `set_option maxHeartbeats <num>` to increase the limit
-/
#guard_msgs in
set_option maxHeartbeats 40 in
#commands bakery (bakery.replyAny (Request.any (bakery.input 48)) runBakery) | (.guards (saying 15 (at_ 10 5 (-1), 5) twentyOne))

/--
info: #: this evidence is refused, but the reason can't be read:
(deterministic) timeout at `isDefEq`, maximum number of heartbeats (120) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
set_option maxHeartbeats 120 in
#commands bakery (bakery.replyAny (Request.any (bakery.input 48)) runBakery) | (.guards (saying 15 (at_ 10 5 (-1), 5) twentyOne))

/-- The quick reading, cancelled before it starts or not. -/
elab "#reading " c:("cancelled")? ans:term:max "|" w:term : command => do
  let token ← IO.CancelToken.new
  if c.isSome then token.set
  let o ← Cleap.Bridge.M127Boundary.caught <| liftTermElabM do
    let r ← M19Confirm.readAsked ans
    let w ← withTransparency .all (NegShow.normal NegTableGen.readDepth (← M176Written.elabByLean w))
    withTheReader Core.Context (fun c => { c with cancelTk? := some token }) (M19Confirm.rejectedReason r w)
  logInfo <| match o with
    | .ok (.ok (some _)) => "a reason"
    | .ok _ => "no reason"
    | .error e => if e.isInterrupt then "interrupted" else "an error"

/-- info: a reason -/
#guard_msgs in
#reading (bakery.replyAny (Request.any (bakery.input 48)) runBakery) | (.guards (saying 15 (at_ 10 5 (-1), 5) twentyOne))
/-- info: interrupted -/
#guard_msgs in
#reading cancelled (bakery.replyAny (Request.any (bakery.input 48)) runBakery) | (.guards (saying 15 (at_ 10 5 (-1), 5) twentyOne))

/-! ## The theorem that ties them together -/

/-- info: 'Cleap.Bridge.M224Data.refusalOf_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms refusalOf_eq

end Cleap.Tests.M224Tests
