import Cleap.Bridge.M128Typed
import Cleap.Bridge.M98Client
import Cleap.Bridge.NegShow

/-!
# Cleap.Bridge.M128Tests: the kernel's reason, kept and lost (step M128)

doc/reports/REPORT-M128.md. Each feed is checked by the route of `#logic_neg_confirm` and by the adapter, each on a copy of the state that is dropped.
-/

open Lean Meta Elab Command
open Cleap.Bridge.M98Client Cleap.Bridge.NegTable Cleap.Bridge.M19Cert
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M128Typed Cleap.Bridge.M128Verdict
open Cleap.Bridge.M19Confirm (checked)

namespace Cleap.Bridge.M128Tests

/-- The two lines that show `boxes` to have no result at a `k` of 1 to 2,000 for `c = 1`, and of 2,001 to 4,000 for `c = 2`, and so on. With another `c` the first line is wrong. -/
def lines (c : Int) : Derivation :=
  ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], c)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 2000 * c - 1999)⟩], .line 1⟩

/-- Runs `x` and drops all it did. An interruption is a value here. -/
def scratch {α : Type} (x : TermElabM α) : CommandElabM (Except Exception α) := fun c s => do
  try return .ok (← liftTermElabM x c (← ST.mkRef (← s.get))) catch e => return .error e

/-- What an exception looks like to someone who catches it: the kind of its message, and its text up to the first name. -/
def look (e : Exception) : BaseIO String := do
  if e.isInterrupt then return "the interruption"
  let kind := if e.isMaxRecDepth then "Meta's own depth limit" else if e.isMaxHeartbeat then "Meta's own heartbeat limit" else "an ordinary error"
  return s!"{kind}: {(← e.toMessageData.toString).takeWhile fun c => c != '\n' && c != '\''}"

/-- Limits for the kernel alone: `Meta` takes its own from the start of the command. The kernel checks at once, as under `atomically`. -/
structure Limits where
  depth : Nat := 512
  beats : Nat := 200000

def Limits.with_ {α : Type} (l : Limits) (x : MetaM α) : MetaM α :=
  withOptions (fun o => Elab.async.set (maxHeartbeats.set (maxRecDepth.set o l.depth) l.beats) false) x

/-- One feed by both routes: what the command's `catch` gets, and what the adapter says. -/
def feed (ans : TermElabM Term) (c : Int) (l : Limits := {}) (stop := false) : CommandElabM Unit := do
  let ask (then_ : M19Confirm.Asked → Expr → TermElabM String) : CommandElabM String := do
    let t ← IO.CancelToken.new
    let o ← withReader ({ · with cancelTk? := some t }) <| scratch do
      let r ← M19Confirm.readAsked (← ans)
      let w ← mkAppM ``Evidence.guards #[← mkAppM ``lines #[toExpr c]]
      if stop then t.set
      then_ r w
    match o with | .ok s => return s | .error e => return s!"throws {← look e}"
  let old ← ask fun r w => do discard <| l.with_ (byLean r w); return "accepted"
  let new ← ask fun r w => do (← l.with_ (outcome r w)).text.toString
  logInfo m!"the command's catch: {old}\nthe adapter: {new.takeWhile (· != '\n')}"

/-- `boxes` at 5 and `k`, about every value. -/
def at_ (k : Nat) : TermElabM Term := `((boxes.replyAny (Request.any (boxes.input 5 $(quote k))) runBoxes))
/-- The same with a table that lacks `guardsClash`. -/
def bareAt (k : Nat) : TermElabM Term := `((boxesBare.replyAny (Request.any (boxesBare.input 5 $(quote k))) runBare))

/--
info: the command's catch: accepted
the adapter: accepted
-/
#guard_msgs in
#eval feed (at_ 1) 1
/-! **A rule that the table doesn't have.** -/
/--
info: the command's catch: throws an ordinary error: (kernel) declaration type mismatch, 
the adapter: rejected: the table doesn't have the rule guardsClash
-/
#guard_msgs in
#eval feed (bareAt 1) 1
/-! **Wrong evidence.** -/
/--
info: the command's catch: throws an ordinary error: (kernel) declaration type mismatch, 
the adapter: rejected: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 1
-/
#guard_msgs in
#eval feed (at_ 1) 2
/-! **Right evidence, stopped by the depth limit**, and by the heartbeat limit. -/
/--
info: the command's catch: throws an ordinary error: (kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
the adapter: undecided: the check stopped at the recursion depth limit
-/
#guard_msgs in
#eval feed (at_ 5001) 3
/--
info: the command's catch: throws an ordinary error: (kernel) deterministic timeout
the adapter: undecided: the check stopped at the heartbeat limit
-/
#guard_msgs in
#eval feed (at_ 1) 1 { beats := 1 }
/-! **Wrong evidence that the kernel rejects, and whose reason can't be read.** -/
/--
info: the command's catch: throws an ordinary error: (kernel) declaration type mismatch, 
the adapter: rejected, and the reading of a reason stopped: maximum recursion depth has been reached
-/
#guard_msgs in
#eval feed (at_ 2001) 1
/-! **The token is set.** -/
/--
info: the command's catch: throws the interruption
the adapter: throws the interruption
-/
#guard_msgs in
#eval feed (at_ 1) 1 {} true

/-! ## What the command says to its user

Until step M107A (PR 1050) both requests ended in the same "maximum recursion depth has been reached". The command now reads the reason at every public number that is written out. Since step M128A it also says when the check stopped. The adapter above still reads the reason as the command did before M107A. -/

/--
error: #logic_neg_confirm: The check stopped at the recursion depth limit. Whether this evidence is valid remains undecided.
(kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
-/
#guard_msgs in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 5001)) runBoxes) by (.guards (lines 3)) as right
/--
error: #logic_neg_confirm: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 2
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (boxes.replyAny (Request.any (boxes.input 5 2001)) runBoxes) by (.guards (lines 1)) as wrong

/-! ## Declarations of one's own -/

/-- A declaration by both routes, `addDecl` and the adapter. -/
def declare (type proof : MetaM Expr) (l : Limits := {}) : CommandElabM Unit := do
  let old ← scratch do l.with_ do discard <| mkAuxLemma [] (← type) (← proof)
  let new ← scratch do match ← l.with_ do auxLemma (← type) (← proof) with
    | .accepted _ => return "accepted"
    | .rejected e => return s!"rejected, with {← look e}"
    | .stopped m e => return s!"stopped at {m.text}, with {← look e}"
  let old ← match old with | .ok _ => pure "accepted" | .error e => look e
  let new ← match new with | .ok s => pure s | .error e => pure s!"throws {← look e}"
  logInfo m!"addDecl: {old}\nthe adapter: {new}"

/-- `Nat.succ True.intro`: the types inside are wrong. The kernel has another constructor for that, and the adapter doesn't take it for a rejected statement. -/
def illTyped : Expr := mkApp (mkConst ``Nat.succ) (mkConst ``True.intro)

/--
info: addDecl: an ordinary error: (kernel) application type mismatch
the adapter: throws an ordinary error: (kernel) application type mismatch
-/
#guard_msgs in
#eval declare (return mkConst ``True) (return mkApp2 (mkConst ``id [0]) (mkConst ``True) illTyped)
/--
info: addDecl: an ordinary error: (kernel) declaration type mismatch, 
the adapter: rejected, with an ordinary error: (kernel) declaration type mismatch,
-/
#guard_msgs in
#eval declare (return mkConst ``False) (return mkConst ``True.intro)
/--
info: addDecl: an ordinary error: (kernel) unknown constant 
the adapter: throws an ordinary error: (kernel) unknown constant
-/
#guard_msgs in
#eval declare (return mkConst ``True) (return mkConst `Cleap.Bridge.M128Tests.missing)
/--
info: addDecl: an ordinary error: (kernel) type of theorem 
the adapter: throws an ordinary error: (kernel) type of theorem
-/
#guard_msgs in
#eval declare (return mkConst ``Nat) (return mkRawNatLit 1)

/-! ## Every check has the whole limit

The same right proof again and again on one thread, each time with 5 thousand heartbeats. One check needs less, two need more. -/

/-- `n` checks of `(List.range 50).length = 50`, by `check`. -/
def again (n : Nat) (check : Environment → Declaration → Except Kernel.Exception Environment) : CommandElabM Unit := do
  let env ← getEnv
  let list := mkApp (mkConst ``List.range) (mkRawNatLit 50)
  let len := mkApp2 (mkConst ``List.length [0]) (mkConst ``Nat) list
  let type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Nat) len (mkRawNatLit 50)
  let decl : Declaration := .thmDecl { name := `again, levelParams := [], type, value := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkRawNatLit 50) }
  let answers := (List.range n).map fun _ => match check env decl with
    | .ok _ => "accepted" | .error .deterministicTimeout => "heartbeats" | .error _ => "another failure"
  logInfo m!"{answers}"

/-! The kernel's function as it is: what the first check used is missing from the second. -/
/-- info: [accepted, heartbeats, heartbeats, heartbeats, heartbeats] -/
#guard_msgs in
#eval again 5 fun env d => env.addDeclCore 5000 5000 d none
/-- info: [accepted, accepted, accepted, accepted, accepted] -/
#guard_msgs in
#eval again 5 fun env d => checkFresh env 5000 5000 d none

/-! ## An interruption that became a message

`NegShow.confirms`, which `#logic_neg_show` uses, asks the kernel itself. It turned every constructor into text, `interrupted` too, so an interruption counted as a claim that isn't confirmed. Since step M143A it is thrown on. -/

/-- `True`, which the kernel would accept, with the token set. -/
def shown : CommandElabM Unit := do
  let t ← IO.CancelToken.new
  t.set
  let o ← scratch do
    let x : MetaM (Except (NegShow.Unconfirmed MessageData) Unit) := withTheReader Core.Context ({ · with cancelTk? := some t }) do
      NegShow.confirms { statement := mkConst ``True, proof := mkConst ``True.intro }
    match ← x with
    | .ok () => return "confirmed"
    | .error m => return s!"not confirmed: {← m!"{m}".toString}"
  match o with | .ok s => logInfo s | .error e => logInfo s!"throws {← look e}"

/--
info: throws the interruption
-/
#guard_msgs in
#eval shown

end Cleap.Bridge.M128Tests
