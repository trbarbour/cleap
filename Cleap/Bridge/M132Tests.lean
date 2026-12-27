import Cleap.Bridge.M132Policy
import Cleap.Bridge.M116Tests
import Cleap.Bridge.E8Rollback

/-!
# Cleap.Bridge.M132Tests: both policies on the same evidence, with interruptions, a reason of other evidence and repeated checks (step M132)

doc/TASK-LEAN-AFTER-1017.md M132; doc/reports/REPORT-M132.md. The queries are `M98Client`'s, and the evidence and the way to write limits are `M116Tests`'.
-/

open Cleap.Source (Val)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M19Cert
open Cleap.Bridge.M98Client Cleap.Bridge.M116Tests Cleap.Bridge.M132Policy
open Lean Meta Elab

namespace Cleap.Bridge.M132Tests

/-- What `x` leaves in this module: declarations, and entries of extensions. Everything is counted that goes to the module's file. -/
def leaves {α : Type} (x : Command.CommandElabM α) : Command.CommandElabM (Except Exception α × Nat × Nat) := do
  let before ← E8Rollback.exported
  let o ← caught x
  let (ds, es) := E8Rollback.gained before (← E8Rollback.exported)
  return (o, ds.length, es.length)

/-- One request by a policy, and what it says. -/
def one (p : Policy) (s : Setup) (ans w : Term) (name : Name) (reader : Expr → MetaM (Option Refusal) := M19Confirm.readRefusal) : Command.CommandElabM String := do
  let (o, ds, es) ← leaves <| Cleap.Meta.Atomic.atomically <| Command.liftTermElabM do
    let r ← M19Confirm.readAsked ans
    let w ← Term.elabTermEnsuringType w (mkConst ``Evidence)
    Term.synthesizeSyntheticMVarsNoPostponing
    confirm p s r (← instantiateMVars w) (r.query ++ name) reader
  let said ← match o with
    | .ok a => pure a.text
    | .error e => if e.isInterrupt then pure "interrupted" else e.toMessageData.toString
  return if ds + es = 0 then said else s!"{said}; {ds} declarations and {es} entries left"

/-- Both policies, each in the environment from before. They are said once if they agree. -/
def both (s : Setup) (ans w : Term) (reader : Expr → MetaM (Option Refusal) := M19Confirm.readRefusal) : Command.CommandElabM Unit := do
  let a ← Cleap.Meta.Atomic.restoringEnv do one .every s ans w `asked reader
  let b ← Cleap.Meta.Atomic.restoringEnv do one .recovered s ans w `asked reader
  logInfo (if a == b then m!"both: {a}" else m!"every: {a}\nrecovered: {b}")

syntax "#m132 " term:max " by " term:max (" [" m116_limit,* "]")? : command
elab_rules : command
  | `(#m132 $ans by $w $[[$ls,*]]?) => do
    let l ← Command.liftTermElabM <| limits ((ls.map (·.getElems)).getD #[])
    both { limits := l } ans w

local macro "boxes% " k:term:max : term => `((boxes.replyAny (Request.any (boxes.input 5 $k)) runBoxes))
local macro "bare% " k:term:max : term => `((boxesBare.replyAny (Request.any (boxesBare.input 5 $k)) runBare))

/-! ## Accepted, rejected, stopped -/

/- **Accepted by both**, and what the command leaves is left. -/
/--
info: both: accepted; 2 declarations and 4 entries left
-/
#guard_msgs in
#m132 (boxes% 1) by (.guards (by_ 1))
/--
info: #logic_neg_confirm Cleap.Bridge.M98Client.boxes: Cleap.Bridge.M98Client.boxes.asked: there is no result at this input
evidence: Evidence.guards (by_ 1)
The kernel checked the evidence, and no search. That the table's reply holds this evidence is not claimed, nor which other rules apply
---
info: the command leaves 2 declarations and 4 entries
-/
#guard_msgs in
run_cmd do
  let command : Command.CommandElabM Unit := do M19Confirm.elabLogicNegConfirm (← `(#logic_neg_confirm (boxes% 1) by (.guards (by_ 1)) as $(mkIdent `asked)))
  let (_, ds, es) ← Cleap.Meta.Atomic.restoringEnv do leaves command
  logInfo m!"the command leaves {ds} declarations and {es} entries"
/- **Rejected**: the same reason, with and without a proof. -/
/--
info: every: refused, proved: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 1
recovered: refused, as read: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 1
-/
#guard_msgs in
#m132 (boxes% 1) by (.guards (by_ 2))
/--
info: every: refused, proved: the table doesn't have the rule guardsClash
recovered: refused, as read: the table doesn't have the rule guardsClash
-/
#guard_msgs in
#m132 (bare% 5001) by (.guards (by_ 3))
/--
info: every: refused, proved: line 0 is the first that doesn't follow: the divisor doesn't divide -2, the coefficient of unknown 0
recovered: refused, as read: line 0 is the first that doesn't follow: the divisor doesn't divide -2, the coefficient of unknown 0
-/
#guard_msgs in
#m132 (oddSame.reply (Request.make oddSame.input (.ofNat 5) ((isTotal_iff _).mpr (.ofNat 5))) runSame) by (.value (by_ 1))
/- Reading stops: no reason by either. -/
/--
info: both: rejected, without a reason: reading the reason stopped at the depth limit
-/
#guard_msgs in
#m132 (boxes% 2001) by (.guards (by_ 1))
/- **Here `recovered` says more**: the proof of the reason stops, and it doesn't ask for one. -/
/--
info: every: rejected, without a reason: the reason that was read isn't confirmed: the kernel stopped at the depth limit
recovered: refused, as read: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 2
-/
#guard_msgs in
#m132 (boxes% 2001) by (.guards (by_ 1)) [read 20000 200000, reason 100 200000]
/- **Stopped**: a reason needs a proof by both. -/
/--
info: both: refused, proved: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 3
-/
#guard_msgs in
#m132 (boxes% 5001) by (.guards (by_ 1)) [read 40000 200000, reason 40000 200000]
/--
info: both: undecided: the check stopped at the depth limit
-/
#guard_msgs in
#m132 (boxes% 5001) by (.guards (by_ 1)) [read 20000 200000]
/--
info: both: undecided: the check stopped at the depth limit
-/
#guard_msgs in
#m132 (boxes% 5001) by (.guards (by_ 3)) [read 40000 200000, reason 40000 200000]
/--
info: both: refused, proved: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 1
-/
#guard_msgs in
#m132 (boxes% 1) by (.guards (by_ 2)) [check 512 1]

/-! ## A reason that belongs to other evidence

The reader gives the reason of an earlier attempt: line 0 with the constant 7. Such a reader stands for any fault between the reduction and the message. -/

def stale : Refusal := .derivation (.line 0 (.differs ([1, 1, -1], 7)))
/-- Both policies with that reader. -/
def bothStale (ans w : Term) (check : M116Stops.Budget := {}) : Command.CommandElabM Unit := both { limits := { check } } ans w fun _ => return some stale

/- **After a rejection `every` notices and `recovered` repeats it.** -/
/--
info: every: rejected, without a reason: the reason that was read isn't confirmed
recovered: refused, as read: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 7
-/
#guard_msgs in
run_cmd do bothStale (← `(boxes% 1)) (← `(.guards (by_ 2)))
/- After a stop both notice, for wrong evidence and for right evidence. -/
/--
info: both: undecided: the check stopped at the heartbeat limit
-/
#guard_msgs in
run_cmd do bothStale (← `(boxes% 1)) (← `(.guards (by_ 2))) ⟨512, 1⟩
/--
info: both: undecided: the check stopped at the heartbeat limit
-/
#guard_msgs in
run_cmd do bothStale (← `(boxes% 1)) (← `(.guards (by_ 1))) ⟨512, 1⟩
/- Right evidence that is accepted: the reader isn't asked. -/
/--
info: both: accepted; 2 declarations and 4 entries left
-/
#guard_msgs in
run_cmd do bothStale (← `(boxes% 1)) (← `(.guards (by_ 1)))

/-! ## Interruption between two phases -/

/-- A request whose token is set at `g`. -/
def stopAt (g : Gap) (check : M116Stops.Budget := {}) (ans w : Term) : Command.CommandElabM Unit := do
  let say (p : Policy) : Command.CommandElabM String := do
    let t ← IO.CancelToken.new
    withReader ({ · with cancelTk? := some t }) <| one p { limits := { check }, between := fun h => if h == g then t.set else pure () } ans w `stopped
  let (a, b) := (← Cleap.Meta.Atomic.restoringEnv (say .every), ← Cleap.Meta.Atomic.restoringEnv (say .recovered))
  logInfo (if a == b then m!"both: {a}" else m!"every: {a}\nrecovered: {b}")

/--
info: both: #logic_neg_confirm: `Cleap.Bridge.M98Client.boxes.stopped` already exists; the generator does not overwrite or reuse it
-/
#guard_msgs in
run_cmd do stopAt .beforeRead {} (← `(boxes% 1)) (← `(.guards (by_ 2)))
/- `recovered` has no such point after a rejection, and is done. -/
/--
info: both: #logic_neg_confirm: `Cleap.Bridge.M98Client.boxes.stopped` already exists; the generator does not overwrite or reuse it
-/
#guard_msgs in
run_cmd do stopAt .beforeProof {} (← `(boxes% 1)) (← `(.guards (by_ 2)))
/- After a stop it has. -/
/--
info: both: #logic_neg_confirm: `Cleap.Bridge.M98Client.boxes.stopped` already exists; the generator does not overwrite or reuse it
-/
#guard_msgs in
run_cmd do stopAt .beforeProof ⟨512, 1⟩ (← `(boxes% 1)) (← `(.guards (by_ 2)))
/- **Between the check and the installation**: nothing is left, not even the lemma. -/
/--
info: both: #logic_neg_confirm: `Cleap.Bridge.M98Client.boxes.stopped` already exists; the generator does not overwrite or reuse it
-/
#guard_msgs in
run_cmd do stopAt .beforeInstall {} (← `(boxes% 1)) (← `(.guards (by_ 1)))

/-! ## The same check again and again -/

/-- Twelve whole requests in one command, with a limit for the check that one needs most of. -/
def twelve (p : Policy) (beats : Nat) (ans w : Term) : Command.CommandElabM (List String) :=
  (List.range 12).mapM fun _ => Cleap.Meta.Atomic.restoringEnv do
    return (← one p { limits := { check := ⟨512, beats⟩ } } ans w `again).takeWhile (· != ';') |>.toString

/--
info: [accepted]
-/
#guard_msgs in
run_cmd do logInfo m!"{(← twelve .every 20 (← `(boxes% 1)) (← `(.guards (by_ 1)))).eraseDups}"
/--
info: [refused, as read: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 1]
-/
#guard_msgs in
run_cmd do logInfo m!"{(← twelve .recovered 20 (← `(boxes% 1)) (← `(.guards (by_ 2)))).eraseDups}"

/-! ## What is installed -/

run_cmd do discard <| one .recovered {} (← `(boxes% 1)) (← `(.guards (by_ 1))) `kept
/--
info: boxes.kept : AbsentBy boxes.negTable (boxes.input 5 1).env boxes.negQuery.body (Evidence.guards (by_ 1))
-/
#guard_msgs in
#check @boxes.kept
/--
info: 'Cleap.Bridge.M98Client.boxes.kept' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms boxes.kept
/- The name is taken now. -/
/--
info: #logic_neg_confirm: `Cleap.Bridge.M98Client.boxes.kept` already exists; the generator does not overwrite or reuse it
-/
#guard_msgs in
run_cmd do logInfo (← one .recovered {} (← `(boxes% 1)) (← `(.guards (by_ 1))) `kept)

/--
info: 'Cleap.Bridge.M132Policy.table' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms table
/--
info: 'Cleap.Bridge.M132Policy.same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms same
/--
info: 'Cleap.Bridge.M132Policy.proved_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms proved_sound
/--
info: 'Cleap.Bridge.M132Policy.read_every' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms read_every
/--
info: 'Cleap.Bridge.M132Policy.no_less' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms no_less

end Cleap.Bridge.M132Tests
