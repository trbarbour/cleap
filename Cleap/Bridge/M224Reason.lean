import Cleap.Bridge.M159Confirm

/-!
# Cleap.Bridge.M224Reason: `#logic_neg_confirm` with a clock between its parts (step M224, a study)

doc/TASK-LEAN-AFTER-1702.md M224; doc/reports/REPORT-M224.md. `runWith` is the command with any way to read the reason of a refusal, and calls `done` after each part. `scripts/m224` measures with it. `#m224_before` is the command as it was until step M224A, for comparison.
-/

namespace Cleap.Bridge.M224Reason

open Lean Meta
open Cleap.Bridge.M19Confirm (Asked readReason)

/-! ## The command, with a clock between its parts -/

open Lean Elab
open Cleap.Bridge.GraphGen (refuseG addGenThm atomically)
open Cleap.Meta.Messages (Report)

/-- The parts of a command, in their order. Right evidence has no `reason` and no `words`. -/
inductive Part where
  /-- Which table, query and input. -/
  | request
  /-- The evidence is elaborated. -/
  | evidence
  /-- The kernel's check. -/
  | check
  /-- Why it is refused. -/
  | reason
  /-- The reason in words. -/
  | words
  /-- Right evidence: the theorem and the message. -/
  | theorem_
  deriving DecidableEq, Repr

/-- The reason in words. -/
@[noinline] def wordsOf (why : M19Cert.Refusal) : BaseIO String := return why.text

/-- How the reason is read after a rejection. -/
abbrev Reader := Asked → Expr → MetaM (Except Exception (Option M19Cert.Refusal))

/-- **`M19Confirm.runConfirm` for evidence that the user supplies, with any reader of the reason.** `done` is called after each part. A stop is as in the command, with the command's own reader and its proof. -/
def runWith (cmd : Name) (read : Reader) (ans w : Term) (nm : Name) (done : Part → BaseIO Unit := fun _ => pure ()) : TermElabM Report := do
  let refuse {α : Type} (msg : MessageData) : MetaM α := refuseG cmd msg
  let r ← M19Confirm.readAsked ans
  let name := r.query ++ nm
  if (← getEnv).contains name then
    refuse m!"`{name}` already exists; the generator does not overwrite or reuse it"
  done .request
  let w ← M176Written.elabEvidence w
  if w.hasMVar || w.hasFVar then refuse m!"the evidence isn't fully determined: {w}"
  done .evidence
  let refused {α : Type} (why : M19Cert.Refusal) : MetaM α := do
    let text ← wordsOf why
    done .words
    refuse m!"this evidence is refused: {text}\nOther evidence may exist"
  let verdict ← M19Confirm.checked r w
  done .check
  let ok ← match verdict with
    | .accepted ok => pure ok
    | .rejected e =>
      let why ← read r w
      done .reason
      match why with
      | .ok (some why) => refused why
      | .ok none => throw e
      | .error x => refuse m!"this evidence is refused, but the reason can't be read:\n{x.toMessageData}"
    | .stopped limit e =>
      if let .ok (some why) ← readReason r w then
        if ← M19Confirm.proves r w why then refused why
      let advice := if limit == .heartbeats then ", use `set_option maxHeartbeats <num>` to increase the limit" else ""
      refuse m!"The check stopped at {limit.text}. Whether this evidence is valid remains undecided.\n{e.toMessageData}{advice}"
  let proof ← match r.point? with
    | some (_, total) => mkAppM ``M19Cert.ExcludedBy.of #[ok, total]
    | none => mkAppM ``M19Cert.AbsentBy.of #[ok]
  addGenThm cmd name (← r.at_ ``M19Cert.ExcludedBy ``M19Cert.AbsentBy w) proof
  let what ← match r.point? with
    | some (v, _) => pure m!"the value `{v}` is no result at this input"
    | none => pure m!"there is no result at this input"
  let msg := m!"{cmd} {r.query}: {name}: {what}\nevidence: {w}\nThe kernel checked the evidence, and no search. \
    That the table's reply holds this evidence is not claimed, nor which other rules apply"
  done .theorem_
  return { short := msg, long := msg }

def beforeCmd : Name := .mkSimple "#m224_before"

/-- `#m224_before ans by w as name`: `#logic_neg_confirm` as it was until step M224A, which reads the reason of every refusal by reduction, for comparison. -/
syntax (name := m224Before) "#m224_before " term:max " by " term:max " as " ident : command

@[command_elab m224Before]
def elabM224Before : Command.CommandElab := fun stx => atomically (runWith beforeCmd M19Confirm.readReason ⟨stx[1]⟩ ⟨stx[3]⟩ stx[5].getId)

end Cleap.Bridge.M224Reason
