import Cleap.Bridge.M159Confirm
import Cleap.Bridge.M137Cheap
import Cleap.Bridge.NegFindParts

/-!
# Cleap.Bridge.M224Reason: the reason of a refusal without working every line out again (step M224, a study)

doc/TASK-LEAN-AFTER-1702.md M224; doc/reports/REPORT-M224.md. When the kernel rejects a derivation, `#logic_neg_confirm` reads why by reduction in `Meta`. That works out each line before the wrong one a second time, by a slower reducer than the kernel's. Here the request's rows and the derivation are read as data, and step M23's `check` runs on them as a compiled program.

* `dataOf`: the derivation as data. It follows constructors and written numbers only, and reduces nothing that is long. `none` for anything else.
* `quickReason`: the reason, if all of it is data, or else the command's own reading.

**No command uses this.** What is read becomes a message and nothing else, as it does today: the kernel has rejected the evidence before. After a stop, where the kernel has decided nothing, the command's own reading and its proof stay.
-/

namespace Cleap.Bridge.M224Reason

open Lean Meta
open Cleap.Bridge.LeastPoint (Con system)
open Cleap.Bridge.M23Round
open Cleap.Bridge.M19Confirm (Asked readReason)
open Cleap.Bridge.NegTableGen (readDepth)

/-! ## Evidence as data -/

/-- A natural number that is written with digits, with or without `OfNat`. -/
def nat? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | .mdata _ e => nat? e
  | .app (.app (.app (.const ``OfNat.ofNat _) (.const ``Nat _)) (.lit (.natVal n))) (.app (.const ``instOfNatNat _) (.lit (.natVal m))) => if n = m then some n else none
  | _ => none

/-- An integer that is written with digits and perhaps a sign, with Lean's own instances. -/
def int? (e : Expr) : Option Int :=
  match e with
  | .mdata _ e => int? e
  | .app (.const ``Int.ofNat _) k => (nat? k).map Int.ofNat
  | .app (.const ``Int.negSucc _) k => (nat? k).map Int.negSucc
  | .app (.app (.app (.const ``OfNat.ofNat _) (.const ``Int _)) (.lit (.natVal n))) (.app (.const ``instOfNat _) (.lit (.natVal m))) => if n = m then some n else none
  | .app (.app (.app (.const ``Neg.neg _) (.const ``Int _)) (.const ``Int.instNegInt _)) k => (int? k).map (- ·)
  | _ => none

/-- The entries of a list of constructors. Lean binds the parts of a long one by `let`. `fuel` bounds the steps. -/
def entries : Nat → Expr → MetaM (Option (List Expr))
  | 0, _ => return none
  | fuel + 1, e => do
    let e ← if e.isLet || e.isMData || e.isHeadBetaTarget then whnfCore e else pure e
    match e with
    | .app (.const ``List.nil _) _ => return some []
    | .app (.app (.app (.const ``List.cons _) _) x) xs => return (← entries fuel xs).map (x :: ·)
    | _ => return none

/-- The head and its arguments, after unfolding nothing but `let`. -/
def parts (e : Expr) : MetaM (Name × Array Expr) := do
  let e ← if e.isLet || e.isMData || e.isHeadBetaTarget then whnfCore e else pure e
  return (e.getAppFn.constName?.getD .anonymous, e.getAppArgs)

def srcOf (e : Expr) : MetaM (Option Src) := do
  match ← parts e with
  | (``Src.row, #[i]) => return (nat? i).map .row
  | (``Src.line, #[i]) => return (nat? i).map .line
  | (``Src.unknown, #[i]) => return (nat? i).map .unknown
  | _ => return none

def ruleOf (e : Expr) : MetaM (Option M23Round.Rule) := do
  match ← parts e with
  | (``Rule.sum, #[ps]) =>
    let some ps ← entries readDepth ps | return none
    let read : Expr → MetaM (Option (Int × Src)) := fun p => do
      let (``Prod.mk, #[_, _, m, s]) ← parts p | return none
      let (some m, some s) := (int? m, ← srcOf s) | return none
      return some (m, s)
    let ps ← ps.mapM read
    return (ps.mapM id).map .sum
  | (``Rule.div, #[d, s]) =>
    let (some d, some s) := (nat? d, ← srcOf s) | return none
    return some (.div d s)
  | _ => return none

def rowOf (e : Expr) : MetaM (Option Row) := do
  let (``Prod.mk, #[_, _, cs, k]) ← parts e | return none
  let some cs ← entries readDepth cs | return none
  return (cs.mapM int?).bind fun cs => (int? k).map (cs, ·)

def lineOf (e : Expr) : MetaM (Option Line) := do
  checkSystem "the reason of a refusal"
  let (``Line.mk, #[how, says]) ← parts e | return none
  let (some how, some says) := (← ruleOf how, ← rowOf says) | return none
  return some ⟨how, says⟩

/-- **The derivation as data**, if it is written out. -/
def dataOf (D : Expr) : MetaM (Option Derivation) := do
  let (``Derivation.mk, #[ls, last]) ← parts D | return none
  let some ls ← entries readDepth ls | return none
  let some ls := (← ls.mapM lineOf).mapM id | return none
  return (← srcOf last).map (⟨ls, ·⟩)

/-! ## The reason -/

section Theory

open Cleap.Source (Ctx Ty Tm)
open Cleap.Bridge.NegTable (Table)
open Cleap.Bridge.ValRule (libXV)
open Cleap.Bridge.M107Read

variable {Γ : Ctx} {a : Ty}

/-- The command's refusal of a derivation, on data, for a table that has the entry. Compiled. -/
def refusalOf (ns : List Nat) (e : Tm Γ a) (D : Derivation) (b : About) : Option M19Cert.Refusal := (b.check (at_ ns) e D).map .derivation

/-- **It is the command's**, if the data is the request's. -/
theorem refusalOf_eq {tbl : Table libXV.Root} {ns : List Nat} {e : Tm Γ a} {D : Derivation} {b : About} (ht : b.root ∈ tbl.names) : refusalOf ns e D b = refusalAt tbl ns e D b := by
  unfold refusalAt
  rw [ite_eq_left ht]
  rfl

end Theory

/-- A query's body as data, if it is written with constructors once its name is unfolded, as the generators write it. The types are read from the term's type. -/
def bodyOf (body : Expr) : MetaM (Option ((Γ : Cleap.Source.Ctx) × (a : Cleap.Source.Ty) × Cleap.Source.Tm Γ a)) := do
  let .app (.app _ Γ) a ← whnf (← inferType body) | return none
  let (some Γ, some a) := (← NegFind.read? Cleap.Source.Ctx Γ, ← NegFind.read? Cleap.Source.Ty a) | return none
  return (M137Cheap.readTm readDepth Γ a (← withTransparency .all (whnf body))).map (⟨Γ, a, ·⟩)

/-- What a derivation is about, as data. -/
def aboutOf (about : Expr) : MetaM (Option M107Read.About) := do
  if about.isConstOf ``M107Read.About.guards then return some .guards
  return (← NegFind.read? (Option Nat) about.appArg!).map .value

/-- The refusal from data. `none` where something isn't data, where the table lacks the entry, and where nothing is wrong. -/
def quick? (r : Asked) (w : Expr) : MetaM (Option M19Cert.Refusal) := do
  let some (about, D) ← M107Read.readDerivation (r.point?.map (·.1)) w | return none
  let some D ← dataOf D | return none
  let some about ← aboutOf about | return none
  let some roots ← NegTableGen.readList NegTableGen.readRoot readDepth (← mkAppM ``NegTable.Table.names #[r.tbl]) | return none
  unless roots.contains about.root do return none
  let some ns ← M107Read.readNums readDepth r.ρ | return none
  let some ⟨_, _, e⟩ ← bodyOf r.body | return none
  return refusalOf ns e D about

/-- **Why the evidence is refused**: from the data, or else as the command reads it. `tryCatchRuntimeEx` throws an interruption on. Any other limit on the way leaves the reading to the command. -/
def quickReason (r : Asked) (w : Expr) : MetaM (Except Exception (Option M19Cert.Refusal)) := do
  if let some why ← tryCatchRuntimeEx (quick? r w) fun _ => return none then return .ok (some why)
  readReason r w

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

def quickCmd : Name := .mkSimple "#m224_confirm"

/-- `#m224_confirm ans by w as name`: `#logic_neg_confirm`, where the reason of a refusal is worked out from data. Experimental (step M224). -/
syntax (name := m224Confirm) "#m224_confirm " term:max " by " term:max " as " ident : command

@[command_elab m224Confirm]
def elabM224Confirm : Command.CommandElab := fun stx => atomically (runWith quickCmd quickReason ⟨stx[1]⟩ ⟨stx[3]⟩ stx[5].getId)

end Cleap.Bridge.M224Reason
