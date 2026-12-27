import Cleap.Bridge.M120Read
import Cleap.Bridge.NegTableGen
import Cleap.Tests.M65Tests

/-!
# Cleap.Tests.M120Tests: the parts of a reply, read together and one by one (step M120)

doc/trace/M120.md. The client is `sum2` of `M5Client`, and `full` a round of its run.
-/

open Lean Meta Elab Term
open Cleap.Source (Val)
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M65Reply
open Cleap.Bridge.M5Client
open Cleap.Bridge.M120Read

namespace Cleap.Tests.M120Tests

/-! ## The same record in every way -/

/-- How many different literals the ways give. -/
def different (answer : Term) : TermElabM Nat := withOptions NegShow.options do
  let shown ← (← NegShow.ask answer).shown
  let lits ← Way.all.mapM fun way => fresh (way.read shown)
  return lits.eraseDups.length

/-- info: [1, 1, 1] -/
#guard_msgs in
run_meta TermElabM.run' do
  logInfo m!"{← [← `(sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) full), ← `(sum2.reply (Request.value (sum2.input 2) (.ofNat 3)) full),
    ← `(sum2.replyAny (Request.any (sum2.input 2)) full)].mapM different}"

/-! ## Failures

Each part is read for itself. An input, a schedule and a number of a round that can't be computed; an unknown input, which is no failure; too little depth. -/

opaque hiddenInput : Val .nat := .ofNat 2
opaque hiddenSchedule : KicsLean.ISchedule := Cleap.Bridge.defaultSchedule
opaque hiddenRound : Nat := 1

/-- The parts that can't be read, or "all are read"; and whether the command shows a message. -/
def missing (answer : Term) (depth : Nat := 16384) : TermElabM String := withOptions (fun o => maxRecDepth.set (NegShow.options o) depth) do
  let got ← each (← (← NegShow.ask answer).shown)
  let bad := got.filterMap fun (f, x) => if x matches .ok _ then none else some f.getString!
  let message ← tryCatchRuntimeEx (do let _ ← NegShow.answerText answer; return "a message") fun _ => return "no message"
  return s!"{if bad.isEmpty then "all are read" else ", ".intercalate bad}; {message}"

/--
info: all are read; a message
status, detail, leftOut; no message
cuts; no message
round, cuts; no message
all are read; a message
cuts, status, detail, leftOut; no message
-/
#guard_msgs in
run_meta TermElabM.run' do
  logInfo ("\n".intercalate [
    ← missing (← `(sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) full)),
    ← missing (← `(sum2.reply (Request.value hiddenInput (.ofNat 4)) full)),
    ← missing (← `(sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) ⟨0, hiddenSchedule, 1⟩)),
    ← missing (← `(sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) ⟨0, defaultSchedule, hiddenRound⟩)),
    ← missing (← `(sum2.reply (Request.value .bot (.ofNat 4)) full)),
    ← missing (← `(sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) full)) 100])

/-! ## An equation for each part

An importing client's use of `value_whole`, and wrong parts, which are refused. -/

/-- Whether the kernel accepts the five equations and the evidence for these literals: those of one answer, about another. -/
def accepts (mine other : Term) : TermElabM Bool := withOptions NegShow.options do
  let (mine, other) := (← (← NegShow.ask mine).shown, ← (← NegShow.ask other).shown)
  let fields := (← Way.together.read other).getAppArgs
  let core ← NegShow.coreOf mine
  let detail ← detailAt mine fields[5]!
  let claims ← (parts.take 4).zipIdx.mapM fun (f, i) => return (← mkAppM f #[mine], fields[i + 2]!)
  let oks ← (claims ++ [(detail, fields[6]!)]).mapM fun (l, r) => do
    return (← NegShow.confirms { statement := ← mkEq l r, proof := ← mkEqRefl r }) matches .ok _
  let whole := (← NegShow.confirms { statement := ← mkEq core (mkAppN (mkConst ``Reply.mk) fields), proof := ← mkEqRefl core }) matches .ok _
  unless oks.all id == whole do throwError "the parts and the whole differ: {oks}, {whole}"
  return whole

/-- info: [true, false] -/
#guard_msgs in
run_meta TermElabM.run' do
  let four ← `(sum2.reply (Request.value (sum2.input 2) (.ofNat 4)) full)
  logInfo m!"{← [four, ← `(sum2.reply (Request.value (sum2.input 2) (.ofNat 3)) full)].mapM (accepts · four)}"

/-- info: 'Cleap.Bridge.M120Read.value_whole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms value_whole
/-- info: 'Cleap.Bridge.M120Read.any_parts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms any_parts

end Cleap.Tests.M120Tests
