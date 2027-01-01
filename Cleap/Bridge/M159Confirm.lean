import Cleap.Bridge.M150Sparse
import Cleap.Bridge.M19Confirm

/-!
# Cleap.Bridge.M159Confirm: `#logic_neg_confirm` with a check that packs the evidence itself (step M159, an experiment)

doc/TASK-LEAN-AFTER-1201.md M159; doc/reports/REPORT-M159.md. Step M150 checks derivations with sums that leave the zeros out. Here that check is inside a private version of the command.

* **The evidence is written as before, and the theorem is the same one**: `confirmPacked` and `confirmPackedAny` are `confirm` and `confirmAny` (`confirmPacked_eq`, `confirmPackedAny_eq`). So the kernel computes the packed check, and the
  theorem that the user gets states today's.
* **Only the check differs.** A refusal and its reason come from today's functions, and so do the words.
* `#m159_confirm`: the command. `#m159_picked`: the same with a rule that keeps today's check for dense evidence (`packs`). Every public command is unchanged by this step. Since step M166A `#logic_neg_confirm` has a faster check of its own, and `plainCheck` is the one that it had.
-/

namespace Cleap.Bridge.M159Confirm

open Cleap.Source (Ctx Ty Tm Env Val)
open Cleap.Bridge.NegTable (Table)
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.M19Cert
open Cleap.Bridge.M23Round (checkGuards checkValue)
open Cleap.Bridge.LeastPoint (system valueSystem)
open Cleap.Bridge.SumFibre (numIx)
open Cleap.Bridge.M150Sparse (checkPackedFast checkPackedFast_eq)

/-! ## The check -/

section
variable {Γ : Ctx} {a : Ty} (tbl : Table libXV.Root) (ρ : Env Γ) (e : Tm Γ a) (v : Val a) (w : Evidence)

/-- `Evidence.ok`, where a derivation is packed first. Other evidence is checked as before. -/
noncomputable def okPacked : Evidence → Bool
  | .guards D => (checkPackedFast (system (numIx ρ) 0 e).1 (system (numIx ρ) 0 e).2 D).isNone
  | .value D => (checkPackedFast (valueSystem ρ e v).1 (valueSystem ρ e v).2 D).isNone
  | w => w.ok ρ e v

theorem okPacked_eq : okPacked ρ e v w = w.ok ρ e v := by
  cases w with
  | rule | sum => rfl
  | guards => exact congrArg Option.isNone checkPackedFast_eq
  | value => exact congrArg Option.isNone checkPackedFast_eq

/-- `confirm`, for the kernel. -/
noncomputable def confirmPacked : Bool := decide (w.root ∈ tbl.names) && okPacked ρ e v w
/-- `confirmAny`, for the kernel. -/
noncomputable def confirmPackedAny : Bool := decide (w.scope = .noResult) && confirmPacked tbl ρ e .bot w

/-- **The packed check is today's check.** -/
theorem confirmPacked_eq : confirmPacked tbl ρ e v w = confirm tbl ρ e v w := by unfold confirmPacked confirm; rw [okPacked_eq]
theorem confirmPackedAny_eq : confirmPackedAny tbl ρ e w = confirmAny tbl ρ e w := by unfold confirmPackedAny confirmAny; rw [confirmPacked_eq]

variable {tbl ρ e v w}

/-- So what it accepts is accepted today. -/
theorem confirm_of_packed (h : confirmPacked tbl ρ e v w = true) : confirm tbl ρ e v w = true := (confirmPacked_eq ..).symm.trans h
theorem confirmAny_of_packed (h : confirmPackedAny tbl ρ e w = true) : confirmAny tbl ρ e w = true := (confirmPackedAny_eq ..).symm.trans h

end

/-! ## The command -/

open Lean Meta Elab
open Cleap.Bridge.GraphGen (refuseG addGenThm atomically)
open Cleap.Bridge.M19Confirm (Asked readAsked propose readReason proves)
open Cleap.Bridge.M128Verdict (Verdict)
open Cleap.Meta.Messages (Report)

/-- How the evidence is checked. The proof of `.accepted` always says that today's check accepts. -/
abbrev Check := Asked → Expr → MetaM (Verdict Exception)

/-- By `confirm` itself, on rows with all their zeros. It is the check that `#logic_neg_confirm` had when this step compared it, until step M166A. -/
def plainCheck : Check := fun r w => do
  let stmt ← mkEq (← r.at_ ``M19Cert.confirm ``M19Cert.confirmAny w) (mkConst ``Bool.true)
  M128Verdict.auxLemma stmt (← mkEqRefl (mkConst ``Bool.true))

/-- By the packed check. -/
def packedCheck : Check := fun r w => do
  let stmt ← mkEq (← r.at_ ``confirmPacked ``confirmPackedAny w) (mkConst ``Bool.true)
  match ← M128Verdict.auxLemma stmt (← mkEqRefl (mkConst ``Bool.true)) with
  | .accepted ok => return .accepted (← mkAppM (if r.point?.isSome then ``confirm_of_packed else ``confirmAny_of_packed) #[ok])
  | v => return v

/-! ### A rule that chooses the check

It looks at the evidence before the kernel does. **The theorem is the same either way**, so a bad choice costs time and nothing else. -/

/-- Whether this is written as the number 0. -/
def isNought : Expr → Bool
  | .mdata _ e => isNought e
  | .app (.app (.app (.const ``OfNat.ofNat _) _) (.lit (.natVal 0))) _ => true
  | .app (.const ``Int.ofNat _) (.lit (.natVal 0)) => true
  | _ => false

/-- The numbers in the lists of integers that are written out in a term, and how many of them are 0. In evidence these are the coefficients of its lines.
Lean elaborates a long list as parts bound by `let`, so those are looked at too. Each part is used once. -/
def written : Expr → Nat × Nat
  | .app (.app (.app (.const ``List.cons _) (.const ``Int _)) x) xs => let (all, noughts) := written xs; (all + 1, if isNought x then noughts + 1 else noughts)
  | .app f x => let (a, b) := (written f, written x); (a.1 + b.1, a.2 + b.2)
  | .letE _ _ e body _ => let (a, b) := (written e, written body); (a.1 + b.1, a.2 + b.2)
  | .mdata _ e => written e
  | _ => (0, 0)

/-- **Pack where at least half of the numbers in the lines are 0.** Evidence without any written number, such as a call of a function, is checked as today. -/
def packs (w : Expr) : Bool := let (all, noughts) := written w; 0 < all && all ≤ 2 * noughts

/-- By the check that the rule chooses. -/
def pickedCheck : Check := fun r w => if packs w then packedCheck r w else plainCheck r w

/-- The parts of the command, in their order. -/
inductive Part where
  /-- Which table, query and input: the answer is elaborated and its type read. -/
  | request
  /-- The evidence is elaborated. -/
  | evidence
  /-- The kernel's check of the evidence. -/
  | check
  /-- The theorem, or the reason for a refusal. -/
  | rest
  deriving DecidableEq, Repr

/-- **The command, with any check and any way to elaborate the evidence**, which is Lean's by default, as in the command until step M176A. `done` is called after each part. It does nothing in the command, and the measurement reads the time in it. The rest is `M19Confirm.runConfirm`, word for word. -/
def runWith (cmd : Name) (check : Check) (ans : Term) (w? : Option Term) (nm : Name) (done : Part → BaseIO Unit := fun _ => pure ()) (elabw : Term → TermElabM Expr := M176Written.elabByLean) : TermElabM Report := do
  let refuse {α : Type} (msg : MessageData) : MetaM α := refuseG cmd msg
  let r ← readAsked ans
  let name := r.query ++ nm
  if (← getEnv).contains name then
    refuse m!"`{name}` already exists; the generator does not overwrite or reuse it"
  done .request
  let w ← match w? with
    | some w => pure w
    | none => match ← propose r with
      | (some w, _) => pure w
      | (none, said) => refuse m!"no evidence found, and none was supplied:\n{"\n".intercalate (said.map ("  " ++ ·))}\n\
          This says nothing about the request, nor about the table's other rules"
  let w ← elabw w
  if w.hasMVar || w.hasFVar then refuse m!"the evidence isn't fully determined: {w}"
  done .evidence
  let refused {α : Type} (why : M19Cert.Refusal) : MetaM α := refuse m!"this evidence is refused: {why.text}\nOther evidence may exist"
  let verdict ← check r w
  done .check
  let ok ← match verdict with
    | .accepted ok => pure ok
    | .rejected e => match ← readReason r w with
      | .ok (some why) => refused why
      | .ok none => throw e
      | .error x => refuse m!"this evidence is refused, but the reason can't be read:\n{x.toMessageData}"
    | .stopped limit e =>
      if let .ok (some why) ← readReason r w then
        if ← proves r w why then refused why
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
  done .rest
  return { short := msg, long := msg }

def packedCmd : Name := .mkSimple "#m159_confirm"

/-- `#m159_confirm ans [by w] as name`: `#logic_neg_confirm`, where the kernel packs a derivation before it adds up its rows. Experimental (step M159). -/
syntax (name := m159Confirm) "#m159_confirm " term:max (&" by " term:max)? " as " ident : command

@[command_elab m159Confirm]
def elabM159Confirm : Command.CommandElab := fun stx =>
  atomically (runWith packedCmd packedCheck ⟨stx[1]⟩ (if stx[2].isNone then none else some ⟨stx[2][1]⟩) stx[4].getId)

def pickedCmd : Name := .mkSimple "#m159_picked"

/-- `#m159_picked ans [by w] as name`: the same, where the kernel packs a derivation only if at least half of the numbers in its lines are 0. Experimental (step M159). -/
syntax (name := m159Picked) "#m159_picked " term:max (&" by " term:max)? " as " ident : command

@[command_elab m159Picked]
def elabM159Picked : Command.CommandElab := fun stx =>
  atomically (runWith pickedCmd pickedCheck ⟨stx[1]⟩ (if stx[2].isNone then none else some ⟨stx[2][1]⟩) stx[4].getId)

def beforeCmd : Name := .mkSimple "#m159_before"

/-- `#m159_before ans [by w] as name`: `#logic_neg_confirm` with the check that it had until step M166A, for comparison. -/
syntax (name := m159Before) "#m159_before " term:max (&" by " term:max)? " as " ident : command

@[command_elab m159Before]
def elabM159Before : Command.CommandElab := fun stx =>
  atomically (runWith beforeCmd plainCheck ⟨stx[1]⟩ (if stx[2].isNone then none else some ⟨stx[2][1]⟩) stx[4].getId)

def beforeReadCmd : Name := .mkSimple "#m176_before"

/-- `#m176_before ans [by w] as name`: `#logic_neg_confirm` as it was until step M176A, which elaborates all evidence by Lean, for comparison. The check is the command's own. -/
syntax (name := m176Before) "#m176_before " term:max (&" by " term:max)? " as " ident : command

@[command_elab m176Before]
def elabM176Before : Command.CommandElab := fun stx =>
  atomically (runWith beforeReadCmd M19Confirm.checked ⟨stx[1]⟩ (if stx[2].isNone then none else some ⟨stx[2][1]⟩) stx[4].getId)

def beforeFastCmd : Name := .mkSimple "#m203_before"

/-- `#m203_before ans [by w] as name`: `#logic_neg_confirm` with the check that it had from step M166A to step M203A, for comparison. The evidence is read as in the command. -/
syntax (name := m203Before) "#m203_before " term:max (&" by " term:max)? " as " ident : command

@[command_elab m203Before]
def elabM203Before : Command.CommandElab := fun stx =>
  atomically (runWith beforeFastCmd M19Confirm.rowsChecked ⟨stx[1]⟩ (if stx[2].isNone then none else some ⟨stx[2][1]⟩) stx[4].getId (elabw := M176Written.elabEvidence))

end Cleap.Bridge.M159Confirm
