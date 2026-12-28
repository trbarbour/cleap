import Cleap.Bridge.M139Stop
import Cleap.Bridge.M132Tests

/-!
# Cleap.Bridge.M139Tests: a reason after a stopped check, said as read or with a proof (step M139)

doc/TASK-LEAN-AFTER-1033.md M139; doc/reports/REPORT-M139.md. Each request is judged by the three routes of `M139Stop`. The queries are `M98Client`'s, and the evidence and the way to write limits are `M116Tests`'. An answer also says what was left behind, if anything was.
-/

open Cleap.Source (Val)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M19Cert
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M98Client Cleap.Bridge.M116Tests Cleap.Bridge.M139Stop
open Cleap.Bridge.M116Stops (Stop Budget)
open Cleap.Bridge.M132Policy (Gap Setup)
open Cleap.Bridge.M132Tests (leaves)
open Lean Meta Elab

namespace Cleap.Bridge.M139Tests

abbrev Reader := M19Confirm.Asked → Expr → MetaM (Except Stop (Option Refusal))

/-- One request by a route, and what it says and leaves. -/
def one (route : Route) (s : Setup) (ans w : Term) (name : Name) (reader : Reader := reading) : Command.CommandElabM String := do
  let (o, ds, es) ← leaves <| Cleap.Meta.Atomic.atomically <| Command.liftTermElabM do
    let r ← M19Confirm.readAsked ans
    let w ← Term.elabTermEnsuringType w (mkConst ``Evidence)
    Term.synthesizeSyntheticMVarsNoPostponing
    confirm route s r (← instantiateMVars w) (r.query ++ name) reader
  let said ← match o with
    | .ok a => pure a.text
    | .error e => if e.isInterrupt then pure "interrupted" else e.toMessageData.toString
  return if ds + es = 0 then said else s!"{said}; {ds} declarations and {es} entries left"

def Route.text : Route → String
  | .raw => "raw" | .whole => "whole" | .linked => "linked"

/-- The answers of all routes, each in the environment from before. Equal answers are said once. -/
def answers (ask : Route → Command.CommandElabM String) : Command.CommandElabM Unit := do
  let said ← [Route.raw, .whole, .linked].mapM fun route => return (Route.text route, ← Cleap.Meta.Atomic.restoringEnv (ask route))
  let groups := (said.map (·.2)).eraseDups.map fun a => (", ".intercalate ((said.filter (·.2 == a)).map (·.1)), a)
  logInfo ("\n".intercalate (groups.map fun (rs, a) => s!"{if groups.length = 1 then "all" else rs}: {a}"))

syntax "#m139 " term:max " by " term:max (" [" m116_limit,* "]")? : command
elab_rules : command
  | `(#m139 $ans by $w $[[$ls,*]]?) => do
    let l ← Command.liftTermElabM <| limits ((ls.map (·.getElems)).getD #[])
    answers fun route => one route { limits := l } ans w `asked

local macro "boxes% " k:term:max : term => `((boxes.replyAny (Request.any (boxes.input 5 $k)) runBoxes))
/-- `n`, as a computation that the kernel does and `Meta` can't. -/
abbrev slow (n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun _ n => n + 1) n
/-- A request about one value, with an answer of `Val.ofNat k`. -/
local macro "odd% " k:term:max : term => `((oddSame.reply (Request.make oddSame.input (.ofNat $k) ((isTotal_iff _).mpr (.ofNat $k))) runSame))

/-! ## The five cases of step M128A, under Lean's usual limits -/

/- 1. Accepted. -/
/--
info: all: accepted; 2 declarations and 4 entries left
-/
#guard_msgs in
#m139 (boxes% 1) by (.guards (by_ 1))
/- 2. Rejected, and a reason is read. No route proves it, as step M132 advises. -/
/--
info: all: refused, as read: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 2
-/
#guard_msgs in
#m139 (boxes% 2001) by (.guards (by_ 1))
/- 3. Rejected, and the reading stops. -/
/--
info: all: rejected, without a reason: reading the reason stopped at the depth limit
-/
#guard_msgs in
#m139 (boxes% (slow 2001)) by (.guards (by_ 1))
/- 4. **Stopped, and a reason is read.** The kernel stops again on the command's own refusal, and proves the linked one. -/
/--
info: raw: refused, as read: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 3
whole: undecided: the check stopped at the depth limit
linked: refused, proved: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 3
-/
#guard_msgs in
#m139 (boxes% 5001) by (.guards (by_ 1))
/--
info: raw: refused, as read: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 500001
whole: undecided: the check stopped at the depth limit
linked: refused, proved: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 500001
-/
#guard_msgs in
#m139 (boxes% 1000000001) by (.guards (by_ 1))
/- 5. Stopped, and no reason: right evidence, and a number that can't be read. -/
/--
info: all: undecided: the check stopped at the depth limit
-/
#guard_msgs in
#m139 (boxes% 5001) by (.guards (by_ 3))
/--
info: all: undecided: the check stopped at the depth limit
-/
#guard_msgs in
#m139 (boxes% (slow 5001)) by (.guards (by_ 1))

/-! ## The other kinds of request and evidence -/

/- About one value: with the value's equation, and with the guards alone. -/
/--
info: raw: refused, as read: line 0 is the first that doesn't follow: what follows is another row: [0, 0, 1] with the constant -20001
whole: undecided: the check stopped at the depth limit
linked: refused, proved: line 0 is the first that doesn't follow: what follows is another row: [0, 0, 1] with the constant -20001
-/
#guard_msgs in
#m139 (odd% 20001) by (.value ⟨[⟨.sum [(1, .row 2)], ([0, 0, 0], 7)⟩], .line 0⟩)
/--
info: raw: refused, as read: line 0 is the first that doesn't follow: the divisor doesn't divide -2, the coefficient of unknown 0
whole, linked: refused, proved: line 0 is the first that doesn't follow: the divisor doesn't divide -2, the coefficient of unknown 0
-/
#guard_msgs in
#m139 (odd% 5001) by (.guards (by_ 1)) [check 512 1]
/- Evidence that isn't a derivation has no link. The whole refusal is proved then, where that is within the limits. -/
/--
info: raw: refused, as read: 3 rows need a multiplier each, and there are 2
whole, linked: refused, proved: 3 rows need a multiplier each, and there are 2
-/
#guard_msgs in
#m139 (boxes% 1) by (.rule (.inl (.freeN 3 [0, 1]))) [check 1 200000]

/- **Nor does evidence about one value, for a request about every value.** The refusal needs no public number, and so none is read: this one can't be. -/
/--
info: raw: refused, as read: it is about one value, and the request is about every value
whole, linked: refused, proved: it is about one value, and the request is about every value
-/
#guard_msgs in
#m139 (boxes% (slow 5001)) by (.value (by_ 1)) [check 1 200000]

/-! ## The proof of the reason stops

Undecided, and not refused. -/

/--
info: raw: refused, as read: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 3
whole, linked: undecided: the check stopped at the depth limit
-/
#guard_msgs in
#m139 (boxes% 5001) by (.guards (by_ 1)) [reason 3 200000]
/--
info: raw: refused, as read: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 3
whole, linked: undecided: the check stopped at the depth limit
-/
#guard_msgs in
#m139 (boxes% 5001) by (.guards (by_ 1)) [reason 512 1]

/-! ## A stale reason

The reader gives the reason of an earlier attempt, for any fault between the reduction and the message. **`raw` then calls right evidence refused.** -/

def stale : Reader := fun _ _ => return .ok (some (.derivation (.line 0 (.differs ([1, 1, -1], 7)))))
def asked (ans w : Term) (check : Budget := {}) : Command.CommandElabM Unit := answers fun route => one route { limits := { check } } ans w `asked stale

/--
info: raw: refused, as read: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 7
whole, linked: undecided: the check stopped at the depth limit
-/
#guard_msgs in
run_cmd do asked (← `(boxes% 5001)) (← `(.guards (by_ 3)))
/--
info: raw: refused, as read: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 7
whole, linked: undecided: the check stopped at the depth limit
-/
#guard_msgs in
run_cmd do asked (← `(boxes% 5001)) (← `(.guards (by_ 1)))
/--
info: raw: refused, as read: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 7
whole, linked: undecided: the check stopped at the heartbeat limit
-/
#guard_msgs in
run_cmd do asked (← `(boxes% 1)) (← `(.guards (by_ 1))) ⟨512, 1⟩

/-! ## Interruption between two phases, after a stop -/

/-- A request whose token is set at `g`. It says so if the request never came to `g`. -/
def stopAt (g : Gap) (ans w : Term) (check : Budget := {}) : Command.CommandElabM Unit := answers fun route => do
  let t ← IO.CancelToken.new
  let said ← withReader ({ · with cancelTk? := some t }) <| one route { limits := { check }, between := fun h => if h == g then t.set else pure () } ans w `cut
  return if ← t.isSet then said else s!"{said} (never came there)"

/--
info: all: interrupted
-/
#guard_msgs in
run_cmd do stopAt .beforeRead (← `(boxes% 5001)) (← `(.guards (by_ 1)))
/- `raw` has no proof, and so no such point. -/
/--
info: raw: refused, as read: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 3 (never came there)
whole, linked: interrupted
-/
#guard_msgs in
run_cmd do stopAt .beforeProof (← `(boxes% 5001)) (← `(.guards (by_ 1)))
/- An accepted lemma isn't left either. -/
/--
info: all: interrupted
-/
#guard_msgs in
run_cmd do stopAt .beforeInstall (← `(boxes% 1)) (← `(.guards (by_ 1)))
/- Interrupted inside the proof, and inside the reading. -/
/--
info: raw: refused, as read: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 3
whole, linked: interrupted
-/
#guard_msgs in
#m139 (boxes% 5001) by (.guards (by_ 1)) [!reason]
/--
info: all: interrupted
-/
#guard_msgs in
#m139 (boxes% 5001) by (.guards (by_ 1)) [!read]

/-! ## A retry that succeeds installs the command's theorem

First stopped, then refused, then with a larger limit for the check, all in one environment. -/

run_cmd do
  let (ans, w) := (← `(boxes% 5001), ← `(.guards (by_ 3)))
  let first ← one .linked {} ans w `kept139
  let wrong ← one .linked {} ans (← `(.guards (by_ 1))) `kept139
  let then_ ← one .linked { limits := { check := ⟨20000, 200000⟩ } } ans w `kept139
  unless first.startsWith "undecided" && wrong.startsWith "refused, proved" && then_.startsWith "accepted" do throwError "{first}\n{wrong}\n{then_}"
/--
info: #logic_neg_confirm Cleap.Bridge.M98Client.boxes: Cleap.Bridge.M98Client.boxes.command139: there is no result at this input
evidence: Evidence.guards (by_ 3)
The kernel checked the evidence, and no search. That the table's reply holds this evidence is not claimed, nor which other rules apply
-/
#guard_msgs in
set_option maxRecDepth 20000 in
#logic_neg_confirm (boxes% 5001) by (.guards (by_ 3)) as command139

/--
info: boxes.kept139 : AbsentBy boxes.negTable (boxes.input 5 5001).env boxes.negQuery.body (Evidence.guards (by_ 3))
-/
#guard_msgs in
#check @boxes.kept139
/- The same statement. The proof was the same too until step M166A, and the lemma shared. Since then the command's lemma is about the check on rows without zeros, and this study keeps the check that it was made with. -/
/--
info: type true, proof false
-/
#guard_msgs in
run_cmd do
  let env ← getEnv
  let some a := env.find? ``boxes.kept139 | throwError "none"
  let some b := env.find? ``boxes.command139 | throwError "none"
  logInfo m!"type {a.type == b.type}, proof {Cleap.Meta.valueOrProof? a == Cleap.Meta.valueOrProof? b}"
/--
info: 'Cleap.Bridge.M98Client.boxes.kept139' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms boxes.kept139

/--
info: 'Cleap.Bridge.M139Stop.same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms same
/--
info: 'Cleap.Bridge.M139Stop.stopped_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms stopped_sound
/--
info: 'Cleap.Bridge.M139Stop.stopped_unproved' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms stopped_unproved
/--
info: 'Cleap.Bridge.M139Link.linkAny' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M139Link.linkAny
/--
info: 'Cleap.Bridge.M139Link.linkValue' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms M139Link.linkValue

end Cleap.Bridge.M139Tests
