import Cleap.Bridge.M14Find
import Cleap.Bridge.M107Read
import Cleap.Bridge.M128Verdict
import Cleap.Bridge.M139Link
import Cleap.Bridge.M176Written
import Cleap.Bridge.M206Lazy
import Cleap.Bridge.M224Data
import Cleap.Bridge.M19Cert
import Cleap.Bridge.M48Read
import Cleap.Bridge.NegTableGen

/-!
# Cleap.Bridge.M19Confirm: `#logic_neg_confirm`, a "no result" confirmed by its certificate alone (step M19, an experiment)

doc/TASK-LEAN-AFTER-476.md, M19; doc/reports/REPORT-M19.md. For an answer `ans` of a generated table (`q.reply …` or `q.replyAny …`):

```
#logic_neg_confirm ans by (.rule (.inl (.freeN 4 [1, 1, 1]))) as name
#logic_neg_confirm ans by (.guards D) as name
#logic_neg_confirm ans by (.value D) as name
#logic_neg_confirm ans as name
```

It proves `q.name : AbsentBy …` ("there is no result") or `q.name : ExcludedBy …` ("this value is no result"), with the evidence in
the statement. **It says less than `#logic_neg_show`**, which confirms what the command's reply is. The answer is not evaluated here: only its
type is read, which names the table, the query and the request.

**What comes from where.** The enabled rules, the input, the term, the value and its totality are the request's. The kernel builds the rows from
them, so the evidence brings no dimension, order or sign that isn't compared. Without `by`, the evidence comes from the finder of step M14, which
runs as an ordinary program on the rows, outside the kernel; it is checked like any other. Nothing found says nothing.

**Derivations with exact integer bound tightening** (step M48, doc/DECISION-M48.md). `D` is a `M23Round.Derivation`: rows added up, and rows divided by a number that
divides each coefficient, with the bound moved to the nearest integer inside. For integers that is exact: `2x ≤ 1` says `x ≤ 0`, and `2x ≥ 1` says `x ≥ 1`. `.guards D` is about the
guards. It needs the entry `guardsClash` in the table and can exclude every value. `.value D` also uses the equation of the requested value. It needs `valueClash` and is
about that value only. A refusal names the first line that doesn't follow, also where a public number is large (step M107A).
After the kernel has refused a derivation that is written out, its reason is worked out from data by a compiled program, `M107Read.refusalAt` itself (`M224Data`, step M224A), and otherwise by reduction. Reduction can't read a reason that is some hundred lines deep, or needs a number that is itself a long computation. Then no line is named. **Where the kernel stops at a limit, a reason is named only if the kernel proves it. Otherwise the command says that nothing is decided** (steps M128A, M139A). No finder of this command makes a derivation: they are always supplied.

**The kernel's check** of a derivation works on rows without zeros (`M166Rows`, step M166A), and finds them in a tree, with functions written for the kernel (`M203Fast`, step M203A). For the first 16 lines it looks a row up only when a line asks for it, so a wrong line there is refused before all rows are made (`M206Lazy`, step M206A). It is proved equal to `confirm`, which the theorem states.

**Reading the evidence.** A derivation that is written out is read from its syntax, and its term is the one that Lean's elaborator gives (`M176Written`, step M176A). All other evidence is elaborated by Lean.

**Registration.** The computation is a lemma of its own, which the kernel checks once (as `decide +kernel` does). The theorem goes through
`addGenTheorem`, which is unchanged. `#logic_neg_show` and `#logic_neg_table` are unchanged too.
-/

namespace Cleap.Bridge.M19Confirm

open Lean Meta Elab
open Cleap.Bridge.GraphGen (refuseG addGenThm atomically)
open Cleap.Bridge.NegTableGen (readList readNat readInt readRoot readDepth certStx intStx)
open Cleap.Bridge.M14Find (Budget answer elimSharp)
open Cleap.Bridge.AbsCases (Row)
open Cleap.Bridge.ValRule (libXV)
open Cleap.Meta.Messages (Report)

/-- The command's name in messages. -/
def confirmCmd : Name := .mkSimple "#logic_neg_confirm"

/-- The budget that step M14 advises. -/
def advised : Budget := ⟨500, 500, 10 ^ 9⟩

/-! ## The request, from the type of an answer -/

/-- What an answer's type names. No field comes from the answer's value. -/
structure Asked where
  /-- The query, whose name the theorem gets. -/
  query : Name
  tbl : Expr
  ρ : Expr
  body : Expr
  /-- The value and the proof that it is total, where the request is about one. -/
  point? : Option (Expr × Expr)

def refuse {α : Type} (msg : MessageData) : MetaM α := refuseG confirmCmd msg

/-- Reads the request. -/
def readAsked (ans : Term) : TermElabM Asked := do
  let a ← Term.withoutErrToSorry do
    let a ← Term.elabTerm ans none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars a
  let ty := (← instantiateMVars (← inferType a)).headBeta
  let isValue := ty.isAppOf ``Cleap.Bridge.NegTable.Answer
  unless isValue || ty.isAppOf ``Cleap.Bridge.NegTable.AnyAnswer do
    refuse m!"`{a}` is not an answer of a table: {ty}"
  if ty.hasMVar || ty.hasFVar then refuse m!"the request isn't fully determined: {ty}"
  let args := ty.getAppArgs
  let (L, q, tbl, req) := (args[2]!, args[4]!, args[5]!, args[6]!)
  unless ← isDefEq L (mkConst ``Cleap.Bridge.ValRule.libXV) do refuse m!"the table isn't one of the command's library"
  let some (.str query "negQuery") := q.getAppFn.constName? | refuse m!"`{q}` is no query of `#logic_neg_table`"
  let body ← mkAppM ``Cleap.Bridge.NegTable.NegQuery.body #[q]
  let r ← whnf req
  let fields := r.getAppArgs
  if isValue then
    unless r.isAppOfArity ``Cleap.Bridge.NegTable.Request.mk 8 do refuse m!"the request isn't built from its parts: {req}"
    if (← whnf fields[7]!).isConstOf ``Bool.true then
      refuse m!"the request asks for every rule that applies. One certificate doesn't show that a list is complete"
    return { query, tbl, body, ρ := ← mkAppM ``Cleap.Bridge.NegTable.Inp.env #[fields[3]!], point? := some (fields[4]!, fields[5]!) }
  unless r.isAppOfArity ``Cleap.Bridge.NegTable.AnyRequest.mk 5 do refuse m!"the request isn't built from its parts: {req}"
  return { query, tbl, body, ρ := ← mkAppM ``Cleap.Bridge.NegTable.Inp.env #[fields[3]!], point? := none }

/-- `f tbl ρ e v w`, or `g tbl ρ e w` for a request about every value. -/
def Asked.at_ (r : Asked) (f g : Name) (w : Expr) : MetaM Expr :=
  match r.point? with
  | some (v, _) => mkAppM f #[r.tbl, r.ρ, r.body, v, w]
  | none => mkAppM g #[r.tbl, r.ρ, r.body, w]

/-! ## Evidence from the finder -/

/-- A row read off a term, by reduction. -/
def readRow (e : Expr) : MetaM (Option Row) := do
  let e ← withTransparency .all (whnf e)
  unless e.isAppOfArity ``Row.mk 3 do return none
  let args := e.getAppArgs
  let some cs ← readList readInt readDepth args[0]! | return none
  let k ← withTransparency .all (whnf args[1]!)
  let k? ← if k.isAppOfArity ``Option.some 2 then readInt k.appArg! else pure none
  let r ← withTransparency .all (whnf args[2]!)
  return some ⟨cs, k?, if r.isConstOf ``Cleap.Source.Rel.eq then .eq else .le⟩

/-- `guardRows` or `valueRows`, read off the request by reduction. -/
def readRows (e : Expr) : MetaM (Option (Nat × List Row)) := do
  let o ← withTransparency .all (whnf e)
  unless o.isAppOfArity ``Option.some 2 do return none
  let p ← withTransparency .all (whnf o.appArg!)
  unless p.isAppOfArity ``Prod.mk 4 do return none
  let (some n, some rows) := (← readNat p.appFn!.appArg!, ← readList readRow readDepth p.appArg!) | return none
  return some (n, rows)

/-- **Evidence from the finder of step M14**: a sum of the guards, where the table has `freeN`; else, for a value, a sum with its equation, where
the table has `valueClash`. The second component says how each ended. -/
def propose (r : Asked) : MetaM (Option Term × List String) := do
  let some roots ← readList readRoot readDepth (← mkAppM ``Cleap.Bridge.NegTable.Table.names #[r.tbl])
    | refuse m!"the table's rules can't be read"
  let mut said := []
  if roots.contains (.inl .freeN) then
    match ← readRows (← mkAppM ``M19Cert.guardRows #[r.ρ, r.body]) with
    | none => said := said ++ ["freeN: no guards to add up"]
    | some (n, rows) =>
      let reply := answer (elimSharp advised) n rows
      if let some ls := reply.vector then
        return (some (← `(M19Cert.Evidence.rule $(certStx (.inl (.freeN n ls))))), said)
      said := said ++ [s!"freeN: {reply.text}"]
  if let some (v, _) := r.point? then
    if roots.contains (.inr .valueClash) then
      match ← readRows (← mkAppM ``M19Cert.valueRows #[r.ρ, r.body, v]) with
      | none => said := said ++ ["valueClash: the value's equation isn't read"]
      | some (n, rows) =>
        let reply := answer (elimSharp advised) n rows
        if let some ls := reply.vector then
          return (some (← `(M19Cert.Evidence.sum [$((ls.map intStx).toArray),*])), said)
        said := said ++ [s!"valueClash, with the value's equation: {reply.text}"]
  if said.isEmpty then said := ["the table has neither freeN nor valueClash"]
  return (none, said)

/-! ## A refusal -/

/-- Why evidence is refused, read off `refusal?` by reduction. -/
def readRefusal (e : Expr) : MetaM (Option M19Cert.Refusal) := do
  let o ← withTransparency .all (whnf e)
  unless o.isAppOfArity ``Option.some 2 do return none
  let x ← withTransparency .all (whnf o.appArg!)
  let args := x.getAppArgs
  let r := ``M19Cert.Refusal
  if x.isAppOfArity (r ++ `notEnabled) 1 then return (← readRoot args[0]!).map .notEnabled
  if x.isConstOf (r ++ `oneValue) then return some .oneValue
  let two {α β : Type} (f : Expr → MetaM (Option α)) (g : Expr → MetaM (Option β)) (k : α → β → M19Cert.Refusal) (args : Array Expr) :
      MetaM (Option M19Cert.Refusal) := do
    let (some a, some b) := (← f args[0]!, ← g args[1]!) | return none
    return some (k a b)
  if x.isAppOfArity (r ++ `unknowns) 2 then return ← two readNat readNat .unknowns args
  if x.isAppOfArity (r ++ `length) 2 then return ← two readNat readNat .length args
  if x.isAppOfArity (r ++ `negative) 2 then return ← two readNat readInt .negative args
  if x.isAppOfArity (r ++ `sum) 1 then
    let y ← withTransparency .all (whnf args[0]!)
    let args := y.getAppArgs
    let s := ``M15Sum.Refusal
    if y.isConstOf (s ++ `unread) then return some (.sum .unread)
    if y.isAppOfArity (s ++ `length) 2 then return ← two readNat readNat (fun a b => .sum (.length a b)) args
    if y.isAppOfArity (s ++ `negative) 2 then return ← two readNat readInt (fun a b => .sum (.negative a b)) args
    if y.isAppOfArity (s ++ `leftover) 2 then return ← two readNat readInt (fun a b => .sum (.leftover a b)) args
    if y.isAppOfArity (s ++ `holds) 1 then return (← readInt args[0]!).map fun k => .sum (.holds k)
    return none
  if x.isAppOfArity (r ++ `derivation) 1 then return (← M48Read.readRefused args[0]!).map .derivation
  return some .fails

/-! ## The command -/

/-- **A computation as a lemma**, by the kernel. It is what `decide +kernel` makes, so `Meta` never evaluates it. `f` is the check about one value and `g` the one about every value, and `ofF` and `ofG` prove from them that `confirm … = true`, which the proof of `.accepted` says. The kernel's answer is kept as it is: a check that stopped at a limit isn't evidence that is wrong. -/
def computed (f g ofF ofG : Name) (r : Asked) (w : Expr) : MetaM (M128Verdict.Verdict Exception) := do
  let stmt ← mkEq (← r.at_ f g w) (mkConst ``Bool.true)
  match ← M128Verdict.auxLemma stmt (← mkEqRefl (mkConst ``Bool.true)) with
  | .accepted ok => return .accepted (← mkAppM (if r.point?.isSome then ofF else ofG) #[ok])
  | v => return v

/-- The check with `confirmRows`, which leaves the zeros out of a derivation's rows. The command had it from step M166A to step M203A. -/
def rowsChecked : Asked → Expr → MetaM (M128Verdict.Verdict Exception) :=
  computed ``M166Rows.confirmRows ``M166Rows.confirmRowsAny ``M166Rows.confirm_of_rows ``M166Rows.confirmAny_of_rows

/-- A check with step M203's functions, and `rowsChecked` in reserve.

In a line that adds up very many rows they recurse about twice as deep as `rowsChecked`. So **where the check stops at the recursion depth and the evidence has such a line, `rowsChecked` decides**, with the whole heartbeat limit again. What the command accepted before step M203A is then still accepted. The kernel says whether there is such a line, so the evidence may be a computation. Other stops at that depth, such as those of a public number that is counted, would come again, and that would double the time of the answer. Where a user sets the depth below Lean's ordinary limit, a few levels more can matter for any evidence, so there `rowsChecked` decides after every such stop. -/
def withReserve (f g ofF ofG : Name) (r : Asked) (w : Expr) : MetaM (M128Verdict.Verdict Exception) := do
  match ← computed f g ofF ofG r w with
  | .stopped limit e =>
    if limit == .depth then
      if maxRecDepth.get (← getOptions) < defaultMaxRecDepth then return ← rowsChecked r w
      if ← M128Verdict.holds (← mkEq (mkApp (mkConst ``M203Fast.longSum) w) (mkConst ``Bool.true)) (← mkEqRefl (mkConst ``Bool.true)) then return ← rowsChecked r w
    return .stopped limit e
  | v => return v

/-- The check with `confirmFast`, which makes trees of all rows before it looks at the first line. The command had it from step M203A to step M206A. -/
def treesChecked : Asked → Expr → MetaM (M128Verdict.Verdict Exception) :=
  withReserve ``M203Fast.confirmFast ``M203Fast.confirmFastAny ``M203Fast.confirm_of_fast ``M203Fast.confirmAny_of_fast

/-- **The command's check**: `confirmMixed`, which makes those trees only if the first 16 lines follow and there are more (step M206A). -/
def checked : Asked → Expr → MetaM (M128Verdict.Verdict Exception) :=
  withReserve ``M206Lazy.confirmMixed ``M206Lazy.confirmMixedAny ``M206Lazy.confirm_of_mixed ``M206Lazy.confirmAny_of_mixed

/-- Why the evidence is refused, where that can be read. It is read from an equal term with the public numbers written out, where there is one: `Meta` counts a unary number, and stops at some hundred.
`.error`: the reading failed or stopped at a limit of its own, which says nothing about the evidence. An interruption is thrown on. -/
def readReason (r : Asked) (w : Expr) : MetaM (Except Exception (Option M19Cert.Refusal)) :=
  tryCatchRuntimeEx (.ok <$> do readRefusal ((← M107Read.flatten r.tbl r.ρ r.body (r.point?.map (·.1)) w).getD (← r.at_ ``M19Cert.refusal? ``M19Cert.refusalAny? w)))
    fun x => return .error x

/-- **Why the kernel has rejected the evidence** (step M224A): from data where the query and the derivation are written out, or else as `readReason` has it. Another limit than an interruption, which is thrown on, leaves the reading to `readReason`. -/
def rejectedReason (r : Asked) (w : Expr) : MetaM (Except Exception (Option M19Cert.Refusal)) := do
  if let some why ← tryCatchRuntimeEx (M224Data.quick? r.tbl r.ρ r.body (r.point?.map (·.1)) w) fun _ => return none then return .ok (some why)
  readReason r w

/-- **Whether the kernel proves that `why` is the refusal of `w`.** Nothing is added to the environment.

The proof counts no public number where the evidence is a derivation (`M139Link`). For other evidence the kernel computes the whole refusal. `false` if it says otherwise, or if a limit is reached on the way. An interruption is thrown on. -/
def proves (r : Asked) (w : Expr) (why : M19Cert.Refusal) : MetaM Bool := do
  let made? ← tryCatchRuntimeEx (some <$> do
      let some? ← mkAppM ``Option.some #[toExpr why]
      let proof ← (← M139Link.linkedProof r.tbl r.ρ r.body (r.point?.map (·.1)) w why).getDM (mkEqRefl some?)
      return (← mkEq (← r.at_ ``M19Cert.refusal? ``M19Cert.refusalAny? w) some?, proof))
    fun x => if x.isRuntime then return none else throw x
  let some (statement, proof) := made? | return false
  M128Verdict.holds statement proof

/-- **`#logic_neg_confirm ans [by w] as name`.** -/
def runConfirm (ans : Term) (w? : Option Term) (nm : Name) : TermElabM Report := do
  let r ← readAsked ans
  let name := r.query ++ nm
  if (← getEnv).contains name then
    refuse m!"`{name}` already exists; the generator does not overwrite or reuse it"
  let w ← match w? with
    | some w => pure w
    | none => match ← propose r with
      | (some w, _) => pure w
      | (none, said) => refuse m!"no evidence found, and none was supplied:\n{"\n".intercalate (said.map ("  " ++ ·))}\n\
          This says nothing about the request, nor about the table's other rules"
  let w ← M176Written.elabEvidence w
  if w.hasMVar || w.hasFVar then refuse m!"the evidence isn't fully determined: {w}"
  let refused {α : Type} (why : M19Cert.Refusal) : MetaM α := refuse m!"this evidence is refused: {why.text}\nOther evidence may exist"
  -- The kernel's answer decides what is said. What becomes of the reading of a reason can only add to it.
  let ok ← match ← checked r w with
    | .accepted ok => pure ok
    | .rejected e => match ← rejectedReason r w with
      | .ok (some why) => refused why
      | .ok none => throw e
      | .error x => refuse m!"this evidence is refused, but the reason can't be read:\n{x.toMessageData}"
    | .stopped limit e =>
      -- No kernel has decided anything yet, so a reason that is only read isn't enough.
      if let .ok (some why) ← readReason r w then
        if ← proves r w why then refused why
      let advice := if limit == .heartbeats then ", use `set_option maxHeartbeats <num>` to increase the limit" else ""
      refuse m!"The check stopped at {limit.text}. Whether this evidence is valid remains undecided.\n{e.toMessageData}{advice}"
  let proof ← match r.point? with
    | some (_, total) => mkAppM ``M19Cert.ExcludedBy.of #[ok, total]
    | none => mkAppM ``M19Cert.AbsentBy.of #[ok]
  addGenThm confirmCmd name (← r.at_ ``M19Cert.ExcludedBy ``M19Cert.AbsentBy w) proof
  let what ← match r.point? with
    | some (v, _) => pure m!"the value `{v}` is no result at this input"
    | none => pure m!"there is no result at this input"
  let msg := m!"{confirmCmd} {r.query}: {name}: {what}\nevidence: {w}\nThe kernel checked the evidence, and no search. \
    That the table's reply holds this evidence is not claimed, nor which other rules apply"
  return { short := msg, long := msg }

/-- `#logic_neg_confirm ans [by w] as name`: "no result", or "not this value", for the request of the answer `ans`, proved from the evidence `w`
(or from what the finder of step M14 proposes). Experimental (step M19). -/
syntax (name := logicNegConfirm) "#logic_neg_confirm " term:max (&" by " term:max)? " as " ident : command

@[command_elab logicNegConfirm]
def elabLogicNegConfirm : Command.CommandElab := fun stx =>
  atomically (runConfirm ⟨stx[1]⟩ (if stx[2].isNone then none else some ⟨stx[2][1]⟩) stx[4].getId)

end Cleap.Bridge.M19Confirm
