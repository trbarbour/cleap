import Cleap.Bridge.M116Stops
import Cleap.Bridge.M98Client

/-!
# Cleap.Bridge.M116Tests: evidence checked, explained and interrupted under separate limits (step M116)

doc/TASK-LEAN-AFTER-976.md M116; doc/reports/REPORT-M116.md. The queries are `M98Client`'s, from public commands. Lines are counted from 0. `#logic_neg_confirm` is unchanged, and the first section pins what it says.
-/

open Cleap.Source (Val)
open Cleap.Bridge.NegTable
open Cleap.Bridge.M19Cert
open Cleap.Bridge.M23Round (Derivation)
open Cleap.Bridge.M98Client Cleap.Bridge.M116Stops

namespace Cleap.Bridge.M116Tests

/-- Evidence for `boxes` where the public number divided by 2,000, upwards, is `c`. Wrong elsewhere. -/
def by_ (c : Int) : Derivation :=
  ⟨[⟨.div 2000 (.row 1), ([1, 1, -1], c)⟩, ⟨.sum [(2000, .line 0), (1, .row 2)], ([0, 0, 0], 2000 * c - 1999)⟩], .line 1⟩

/-- **A long derivation, computed**: `n` copies of the second guard, each from the one before, and then the two lines of `by_`. Line `bad` is wrong, if there is one. -/
def long (n : Nat) (bad : Option Nat := none) : Derivation :=
  ⟨((List.range n).map fun i => ⟨.sum [(1, if i = 0 then .row 1 else .line (i - 1))], ([2000, 2000, -2000], if bad = some i then 2 else 1)⟩) ++
    [⟨.div 2000 (.line (n - 1)), ([1, 1, -1], 1)⟩, ⟨.sum [(2000, .line n), (1, .row 2)], ([0, 0, 0], 1)⟩], .line (n + 1)⟩

/-- `n`, as the length of a list: a public number that is computed. -/
def counted (n : Nat) : Nat := (List.replicate n ()).length

/-! ## The harness -/

open Lean Meta Elab

declare_syntax_cat m116_limit
/-- A stage with its depth and its thousands of heartbeats. -/
syntax ident num num : m116_limit
/-- The stage that is interrupted. -/
syntax "!" ident : m116_limit

def stage (x : Ident) : MetaM Stage := match x.getId with
  | `check => return .check
  | `read => return .read
  | `reason => return .reason
  | _ => throwErrorAt x "no stage"

def limits (ls : Array (TSyntax `m116_limit)) : MetaM Limits := ls.foldlM (init := {}) fun l s => match s with
  | `(m116_limit| $x:ident $d:num $b:num) => return match ← stage x with
    | .check => { l with check := ⟨d.getNat, b.getNat⟩ }
    | .read => { l with read := ⟨d.getNat, b.getNat⟩ }
    | .reason => { l with reason := ⟨d.getNat, b.getNat⟩ }
  | `(m116_limit| ! $x:ident) => return { l with interrupt? := some (← stage x) }
  | _ => throwError "no limit"

/-- The number of constants of this module. -/
def constants : CoreM Nat := return (← getEnv).constants.map₂.foldl (fun n _ _ => n + 1) 0

/-- Runs `x` and returns what it threw, an interruption too. Lean shows no message for a command that throws one, so the tests look at it here. -/
def caught {α : Type} (x : Command.CommandElabM α) : Command.CommandElabM (Except Exception α) :=
  fun c s => do try return .ok (← x c s) catch e => return .error e

/-- One run of the harness. With a name, accepted evidence becomes the theorem of that name, checked again as it is added. -/
def run (ans w : Term) (l : Limits) (name? : Option Name) : TermElabM M116Stops.Outcome := do
  let r ← M19Confirm.readAsked ans
  let w ← Term.elabTermEnsuringType w (mkConst ``Evidence)
  Term.synthesizeSyntheticMVarsNoPostponing
  let w ← instantiateMVars w
  let o ← outcome l r w
  if let (.accepted, some name) := (o, name?) then
    let ok ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) (← mkEq (← r.at_ ``confirm ``confirmAny w) (mkConst ``Bool.true))
    let value ← match r.point? with
      | some (_, total) => mkAppM ``ExcludedBy.of #[ok, total]
      | none => mkAppM ``AbsentBy.of #[ok]
    addDecl (.thmDecl { name, levelParams := [], type := ← r.at_ ``ExcludedBy ``AbsentBy w, value })
  return o

/-- The outcome under the limits, each stage's own, and how many constants were added. -/
syntax "#m116 " term:max " by " term:max (" [" m116_limit,* "]")? (" as " ident)? : command
elab_rules : command
  | `(#m116 $ans by $w $[[$ls,*]]? $[as $name]?) => do
    let before ← Command.liftCoreM constants
    let o ← caught <| Cleap.Meta.Atomic.atomically <| Command.liftTermElabM do
      run ans w (← limits ((ls.map (·.getElems)).getD #[])) (name.map (`Cleap.Bridge.M116Tests ++ ·.getId))
    let said ← match o with
      | .ok o => pure m!"{o.text}"
      | .error e => if e.isInterrupt then pure m!"interrupted" else throw e
    let more := (← Command.liftCoreM constants) - before
    logInfo (if more = 0 then said else m!"{said}\n{more} added")

/-- `#logic_neg_confirm`, interrupted after `ms` milliseconds, or from the start. -/
elab "#stop_after " ms:num c:command : command => do
  let before ← Command.liftCoreM constants
  let t ← IO.CancelToken.new
  if ms.getNat = 0 then t.set else discard <| IO.asTask (do IO.sleep ms.getNat.toUInt32; t.set)
  let command : Command.CommandElabM Unit := M19Confirm.elabLogicNegConfirm c
  let o ← caught fun x s => command { x with cancelTk? := some t } s
  let more := (← Command.liftCoreM constants) - before
  match o with
  | .ok () => logInfo "done"
  | .error e => logInfo m!"{if e.isInterrupt then m!"interrupted" else e.toMessageData}, {more} constants left"

local macro "boxes% " k:term:max : term => `((boxes.replyAny (Request.any (boxes.input 5 $k)) runBoxes))
local macro "bare% " k:term:max : term => `((boxesBare.replyAny (Request.any (boxesBare.input 5 $k)) runBare))

/-! ## What the public command says -/

/- **A wrong first line, with its reason** since step M107A. Before that it was lost at the depth limit. 2,001 needs 2 where the evidence says 1. -/
/--
error: #logic_neg_confirm: this evidence is refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 2
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (boxes% 2001) by (.guards (by_ 1)) as wrong
/- **Right evidence, and the check itself is stopped.** The command says so since step M128A. -/
/--
error: #logic_neg_confirm: The check stopped at the recursion depth limit. Whether this evidence is valid remains undecided.
(kernel) deep recursion detected, use `set_option maxRecDepth <num>` to increase the limit
-/
#guard_msgs in
#logic_neg_confirm (boxes% 5001) by (.guards (by_ 3)) as right
/- An entry that the table lacks is found before any number is read. -/
/--
error: #logic_neg_confirm: this evidence is refused: the table doesn't have the rule guardsClash
Other evidence may exist
-/
#guard_msgs in
#logic_neg_confirm (bare% 5001) by (.guards (by_ 3)) as absent
/- **An interruption passes through**, and nothing stays. -/
/--
info: interrupted, 0 constants left
-/
#guard_msgs in
#stop_after 0 #logic_neg_confirm (boxes% 1) by (.guards (by_ 1)) as stopped
/--
info: #logic_neg_confirm Cleap.Bridge.M98Client.boxes: Cleap.Bridge.M98Client.boxes.stopped: there is no result at this input
evidence: Evidence.guards (by_ 1)
The kernel checked the evidence, and no search. That the table's reply holds this evidence is not claimed, nor which other rules apply
-/
#guard_msgs in
#logic_neg_confirm (boxes% 1) by (.guards (by_ 1)) as stopped

/-! ## The harness: evidence and limits -/

/--
info: rejected, without a reason: reading the reason stopped at the depth limit
-/
#guard_msgs in
#m116 (boxes% 2001) by (.guards (by_ 1))
/- **The first wrong line comes back**, with depth for the reading alone. -/
/--
info: refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 2
-/
#guard_msgs in
#m116 (boxes% 2001) by (.guards (by_ 1)) [read 20000 200000]
/- **A limit is said as such**, at each of the three stages. The kernel rejected the evidence each time, so it isn't called undecided. -/
/--
info: rejected, without a reason: reading the reason stopped at the heartbeat limit
-/
#guard_msgs in
#m116 (boxes% 2001) by (.guards (by_ 1)) [read 20000 100]
/--
info: rejected, without a reason: the reason that was read isn't confirmed: the kernel stopped at the depth limit
-/
#guard_msgs in
#m116 (boxes% 2001) by (.guards (by_ 1)) [read 20000 200000, reason 100 200000]
/--
info: rejected, without a reason: the reason that was read isn't confirmed: the kernel stopped at the heartbeat limit
-/
#guard_msgs in
#m116 (boxes% 2001) by (.guards (by_ 1)) [read 20000 200000, reason 512 1]
/- **The check stops, and nothing is said about the evidence**, right or wrong. -/
/--
info: undecided: the check stopped at the depth limit. This says nothing about the evidence
-/
#guard_msgs in
#m116 (boxes% 2001) by (.guards (by_ 2)) [check 100 200000]
/--
info: undecided: the check stopped at the depth limit. This says nothing about the evidence
-/
#guard_msgs in
#m116 (boxes% 2001) by (.guards (by_ 1)) [check 100 200000]
/--
info: undecided: the check stopped at the heartbeat limit. This says nothing about the evidence
-/
#guard_msgs in
#m116 (boxes% 1) by (.guards (by_ 1)) [check 512 1]
/- **A stopped check with a proved reason is a refusal**: the reason has its own proof, under its own limit. -/
/--
info: refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 1
-/
#guard_msgs in
#m116 (boxes% 1) by (.guards (by_ 2)) [check 512 1]
/--
info: refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 2
-/
#guard_msgs in
#m116 (boxes% 2001) by (.guards (by_ 1)) [check 100 200000, read 20000 200000]
/- Other refusals, and a requested value. -/
/--
info: refused: the table doesn't have the rule guardsClash
-/
#guard_msgs in
#m116 (bare% 5001) by (.guards (by_ 3))
/--
info: refused: it is about one value, and the request is about every value
-/
#guard_msgs in
#m116 (boxes% 2001) by (.value (by_ 1))
/--
info: refused: 3 rows need a multiplier each, and there are 2
-/
#guard_msgs in
#m116 (boxes% 2001) by (.rule (.inl (.freeN 3 [0, 1])))
/--
info: refused: line 0 is the first that doesn't follow: the divisor doesn't divide -2, the coefficient of unknown 0
-/
#guard_msgs in
#m116 (oddSame.reply (Request.make oddSame.input (.ofNat 5) ((isTotal_iff _).mpr (.ofNat 5))) runSame) by (.value (by_ 1))

/-! ## A computed number, and long derivations that are computed -/

/--
info: accepted
-/
#guard_msgs in
#m116 (boxes% (counted 300)) by (.guards (by_ 1))
/--
info: rejected, without a reason: reading the reason stopped at the depth limit
-/
#guard_msgs in
#m116 (boxes% (counted 300)) by (.guards (by_ 2))
/--
info: refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 1
-/
#guard_msgs in
#m116 (boxes% (counted 300)) by (.guards (by_ 2)) [read 20000 200000]
/--
info: undecided: the check stopped at the depth limit. This says nothing about the evidence
-/
#guard_msgs in
#m116 (boxes% (counted 300)) by (.guards (by_ 1)) [check 20 200000]
/--
info: accepted
-/
#guard_msgs in
#m116 (boxes% 1) by (.guards (long 100))
/--
info: refused: line 3 is the first that doesn't follow: what follows is another row: [2000, 2000, -2000] with the constant 1
-/
#guard_msgs in
#m116 (boxes% 1) by (.guards (long 100 (some 3)))
/--
info: refused: line 99 is the first that doesn't follow: what follows is another row: [2000, 2000, -2000] with the constant 1
-/
#guard_msgs in
#m116 (boxes% 1) by (.guards (long 100 (some 99)))
/--
info: rejected, without a reason: reading the reason stopped at the heartbeat limit
-/
#guard_msgs in
#m116 (boxes% 1) by (.guards (long 100 (some 99))) [read 512 2000]
/--
info: undecided: the check stopped at the heartbeat limit. This says nothing about the evidence
-/
#guard_msgs in
#m116 (boxes% 1) by (.guards (long 100)) [check 512 20]

/-! ## Interruption, and a second try -/

/- Thrown at each stage, and never an outcome. -/
/--
info: interrupted
-/
#guard_msgs in
#m116 (boxes% 1) by (.guards (by_ 2)) [!check]
/--
info: interrupted
-/
#guard_msgs in
#m116 (boxes% 1) by (.guards (by_ 2)) [!read]
/--
info: interrupted
-/
#guard_msgs in
#m116 (boxes% 1) by (.guards (by_ 2)) [!reason]
/- **The same name works after a refusal, a stop and an interruption**, and once only. -/
/--
info: refused: line 0 is the first that doesn't follow: what follows is another row: [1, 1, -1] with the constant 1
-/
#guard_msgs in
#m116 (boxes% 1) by (.guards (by_ 2)) as again
/--
info: undecided: the check stopped at the heartbeat limit. This says nothing about the evidence
-/
#guard_msgs in
#m116 (boxes% 1) by (.guards (by_ 1)) [check 512 1] as again
/--
info: interrupted
-/
#guard_msgs in
#m116 (boxes% 1) by (.guards (by_ 1)) [!check] as again
/--
info: accepted
1 added
-/
#guard_msgs in
#m116 (boxes% 1) by (.guards (by_ 1)) as again
/--
error: (kernel) constant has already been declared 'Cleap.Bridge.M116Tests.again'
-/
#guard_msgs in
#m116 (boxes% 1) by (.guards (by_ 1)) as again

/-- `atomically`, as it runs the command, around a check that the kernel rejects and then an interruption, as when a caller stops the reading of a reason. The environment is then put back. -/
elab "#interrupted_reading " : command => Cleap.Meta.Atomic.restoringEnv do
  let name := `Cleap.Bridge.M116Tests.rejected
  let o ← caught <| Cleap.Meta.Atomic.atomically (m := Command.CommandElabM) <| Command.liftTermElabM do
    try addDecl (.thmDecl { name, levelParams := [], type := mkConst ``False, value := mkConst ``True.intro }) catch _ => throwInterruptException
  let interrupted := match o with | .ok () => false | .error e => e.isInterrupt
  let left ← match (← getEnv).toKernelEnv.find? name with | none => pure "nothing" | some (.axiomInfo _) => pure "an axiom" | some _ => pure "a constant"
  logInfo m!"interrupted: {interrupted}, left: {left}"

/- **An interruption isn't rolled back.** The command's `catch` lets it through, so the axiom by which Lean replaces a rejected theorem stays in the environment. Lean drops that environment with the interrupted command.
A program that goes on with it must put it back itself. -/
/--
info: interrupted: true, left: an axiom
-/
#guard_msgs in
#interrupted_reading

/-! ## The kernel's count of heartbeats

The count isn't set back between two checks on one thread. So a limit that is enough for one check stops a later equal one, and a second try in the same command can fail at once. -/

/-- The same check, over and over with one limit: on one thread, as a command does it, and through the harness. -/
elab "#twelve_checks " beats:num ans:term:max " by " w:term:max : command => Command.liftTermElabM do
  let r ← M19Confirm.readAsked ans
  let w ← Term.elabTermEnsuringType w (mkConst ``Evidence)
  Term.synthesizeSyntheticMVarsNoPostponing
  let statement ← mkEq (← r.at_ ``confirm ``confirmAny (← instantiateMVars w)) (mkConst ``Bool.true)
  let value ← mkEqRefl (mkConst ``Bool.true)
  let env := (← getEnv).toKernelEnv
  let once (i : Nat) : BaseIO Bool :=
    return (env.addDeclCore (beats.getNat * 1000).toUSize 512 (.thmDecl { name := .num `checked i, levelParams := [], type := statement, value }) none).isOk
  let one ← IO.wait (← BaseIO.asTask ((List.range 12).mapM once) (prio := .dedicated))
  let own ← (List.range 12).mapM fun _ => return (← kernelSays ⟨512, beats.getNat⟩ statement none) matches .proved
  logInfo m!"one thread: {one}\nthe harness: {own}"

/--
info: one thread: [true, true, true, true, true, true, false, false, false, false, false, false]
the harness: [true, true, true, true, true, true, true, true, true, true, true, true]
-/
#guard_msgs in
#twelve_checks 100 (boxes% 1) by (.guards (by_ 1))

/-! ## What the outcomes rest on -/

/-- **A proved line is wrong, and the lines before it aren't**: `line_sound` on the request whose reason the command loses. -/
example : (by_ 1).lines[0]? ≠ none ∧ confirmAny boxes.negTable (Inp.env (boxes.input 5 2001)) boxes.negQuery.body (.guards (by_ 1)) = false := by
  have h : refusalAny? boxes.negTable (Inp.env (boxes.input 5 2001)) boxes.negQuery.body (.guards (by_ 1)) = some (.derivation (.line 0 (.differs ([1, 1, -1], 2)))) := by decide +kernel
  obtain ⟨⟨l, hl, -⟩, -⟩ := line_sound h
  exact ⟨fun hn => (nomatch hl.symm.trans hn), refusedAny h⟩

/--
info: 'Cleap.Bridge.M116Tests.again' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms again
/--
info: 'Cleap.Bridge.M116Stops.line_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms line_sound
/--
info: 'Cleap.Bridge.M116Stops.line_sound_value' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms line_sound_value
/--
info: 'Cleap.Bridge.M116Stops.refused' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms refused

end Cleap.Bridge.M116Tests
