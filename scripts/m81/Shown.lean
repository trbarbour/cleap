import Read
import Seek
import Cleap.Bridge.M19Confirm
import Cleap.Bridge.M81Shown

/-!
# A reply read without its rule left out, and shown to be the displayed one (step M81, private to this directory)

`execute` reads the record that step M65's `core` confirms. Where the status isn't an answer, it looks for evidence that no rule beside the table answers, and the kernel checks
`valueReply ans = r` from the two (`M81Shown.value_exact`). Without such evidence the whole record is read, and confirmed by its own equation (`exact` of step M65). So what is shown is
always the displayed record.
-/

open Lean Meta Elab Command
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M65Reply
open Cleap.Bridge.ValRule (libXV)

open Cleap.Bridge.M81Shown (Evidence)

namespace M81

deriving instance ToExpr for Evidence

/-- The record of `core`, as a term: each field of the reply, and no rule left out. -/
def coreOf (shown : Expr) : MetaM Expr := do
  let ty ← whnfR (← inferType shown)
  let args := ty.getAppArgs
  let fields ← [`round, `names, `cuts, `status, `detail].mapM fun f => mkAppM (``Reply ++ f) #[shown]
  return mkAppN (mkConst ``Reply.mk) (args ++ fields ++ [mkApp (mkConst ``Option.none [0]) (mkConst ``AbsCases.RootX)])

/-- Whether a sum of one or two guards refutes them, by the numbers that `leftOut?` tries for the rule `freeN`. An ordinary program. -/
def pairSum (n : Nat) (rows : List AbsCases.Row) : Bool :=
  (AbsCases.pairProposer n rows).any fun ls =>
    let used := (rows.zip ls).filter (·.2 != 0)
    let sum (f : AbsCases.Row → Int) := (used.map fun (r, l) => (l : Int) * f r : List Int).foldl (· + ·) (0 : Int)
    used.all (fun (r, l) => AbsCases.admits r.rel l && r.const.isSome) && (List.range n).all (fun j => decide (0 ≤ sum (·.coeffs.getD j 0))) && decide (0 < sum (·.const.getD 0))

/-- **The evidence**: fractions that satisfy the guards, for `absentOk`, or else a run. One entry for each number of unknowns that can be peeled off, of which only the last has guards. The rows are read by
reduction, and the fractions are found by an ordinary program. The second part says that the kernel would refuse the evidence, because
`freeN` would have answered. Nothing here is trusted. -/
def fractions (ρ body : Expr) : MetaM (Evidence × Bool) := do
  let some (n, rows) ← M19Confirm.readRows (← mkAppM ``M19Cert.guardRows #[ρ, body]) | return (.run, false)
  let made := rows.filterMap fun r => r.const.map fun k => ({ coeffs := (r.coeffs.map fun c => ((c : Int) : Rat)).toArray, equation := r.rel == .eq, const := (k : Rat) } : M67.Row)
  return match M67.points n made.toArray with
    | some p => (.fractions (List.replicate n (1, []) ++ [p]), false)
    | none => (.run, pairSum n rows)

/-- Whether the rule for parities would have answered beside the table: the first of the two that `leftOut?` tries, and the cheap one. -/
def parityLeft {Γ : Cleap.Source.Ctx} {c : Cleap.Source.Ty} (names : List libXV.Root) (ρ : Cleap.Source.Env Γ) (e : Cleap.Source.Tm Γ c) : Bool :=
  decide ((LeastPoint.system (SumFibre.numIx ρ) 0 e).1 ≤ 4 ∧ (LeastPoint.system (SumFibre.numIx ρ) 0 e).2.length ≤ 8) &&
    (!names.contains (.inl .parity) && (AbsCases.findAtXS true AbsCases.pairProposer [] .parity ρ e).isSome)

/-- The parts of the answer's type: the table, the query, the request. -/
def asked (ty : Expr) : Expr × Expr × Expr := let args := ty.getAppArgs; (args[5]!, args[4]!, args[6]!)

/-- Whether a rule left out is looked for beside this record's status. -/
def looks : M65.AnyRecord → Bool
  | .value r => openValue r.status
  | .any _ r => openAny r.status r.detail

/-- **The equation with the whole reply**, and its proof from `core` and the evidence. Neither premise is checked yet. -/
def confirmation (a ty lit : Expr) (isValue : Bool) (w : Evidence) : MetaM (Expr × Expr) := do
  let shown ← mkAppM (if isValue then ``valueReply else ``anyReply) #[a]
  let (tbl, q, req) := asked ty
  let fields := lit.getAppArgs
  let k := fields.size
  let (status, detail) := (fields[k - 3]!, fields[k - 2]!)
  let rest ← if isValue then mkAppM ``M81Shown.valueRest #[tbl, q, req, status, toExpr w] else mkAppM ``M81Shown.anyRest #[tbl, q, req, status, detail, toExpr w]
  let h1 ← mkExpectedTypeHint (← mkEqRefl lit) (← mkEq (← coreOf shown) lit)
  let yes := mkConst ``true
  let h2 ← mkExpectedTypeHint (← mkEqRefl yes) (← mkEq rest yes)
  let thm := if isValue then ``M81Shown.value_exact else ``M81Shown.any_exact
  let info ← forallMetaTelescopeReducing (← inferType (← mkConstWithFreshMVarLevels thm))
  let (vars, _, concl) := info
  let stmt ← mkEq shown lit
  unless ← isDefEq concl stmt do throwError "the theorem isn't about this answer"
  let n := vars.size
  discard <| isDefEq vars[n - 3]! (toExpr w)
  vars[n - 2]!.mvarId!.assign h1
  vars[n - 1]!.mvarId!.assign h2
  return (stmt, ← instantiateMVars (mkAppN (mkConst thm) vars))

structure Times where
  elaborate : Nat := 0
  read : Nat := 0
  /-- Finding the evidence. -/
  seek : Nat := 0
  statement : Nat := 0
  kernel : Nat := 0
  /-- Reading and confirming the whole record, where the evidence isn't found or not accepted. -/
  again : Nat := 0

def Times.text (t : Times) : String := " ".intercalate ([t.elaborate, t.read, t.seek, t.statement, t.kernel, t.again].map toString)

/-- How the record was confirmed. -/
inductive Path where
  /-- The status is an answer: nothing is left out. -/
  | answer
  /-- By evidence. -/
  | evidence
  /-- No fractions: the look at the other rules is run again, by the kernel alone. -/
  | run
  /-- By reading and confirming the whole record: there is a rule left out, or the evidence isn't accepted. -/
  | whole
  deriving Repr

def Path.name : Path → String
  | .answer => "answer" | .evidence => "evidence" | .run => "run" | .whole => "whole"

/-- **One request.** -/
def execute (e : Term) : TermElabM (M65.Result × Path × Times) := M65.reading do
  let ((a, ty, isValue), t1) ← M65.clocked fun _ => M65.answer e
  let ops ← NegTableGen.operandNames ty.getAppArgs
  let shown ← mkAppM (if isValue then ``valueReply else ``anyReply) #[a]
  let decode (lit : Expr) : MetaM M65.AnyRecord := do
    let bad {α : Type} : MetaM α := throwError "the record isn't of the form that is read: {lit}"
    if isValue then
      let some r := (M65.from? lit : Option ValueReply) | bad
      return .value r
    let ty ← withTransparency .all (M65.normal (← whnf ty).getAppArgs[1]!)
    let some b := (M65.from? ty : Option Cleap.Source.Ty) | bad
    let some r := (M65.from? lit : Option (AnyReply b)) | bad
    return .any b r
  let made : Except MessageData (Expr × M65.AnyRecord × Nat) ← tryCatchRuntimeEx (do
      let ((lit, r), t) ← M65.clocked fun _ => do
        let lit ← withTransparency .all (M65.normal (← coreOf shown))
        return (lit, ← decode lit)
      return .ok (lit, r, t)) fun x => return .error x.toMessageData
  match made with
  | .error why => return (.unread why, .answer, { elaborate := t1 })
  | .ok (lit, r, t2) =>
    let ((w, named), t3) ← M65.clocked fun _ => do
      if !looks r then return (.fractions [], false)
      let (tbl, q, req) := asked ty
      let ρ ← mkAppM ``Inp.env #[← mkAppM (if isValue then ``Request.input else ``AnyRequest.input) #[req]]
      let body ← mkAppM ``NegQuery.body #[q]
      -- the kernel would refuse the evidence then
      if (← withTransparency .all (whnf (← mkAppM ``parityLeft #[← mkAppM ``Table.names #[tbl], ρ, body]))).isConstOf ``true then return (.run, true)
      -- a system that is too large for the look needs no fractions, but some do no harm
      fractions ρ body
    let mut times : Times := { elaborate := t1, read := t2, seek := t3 }
    if named then
      let ((res, _), t6) ← M65.clocked fun _ => M65.execute e .exact
      return (res, .whole, { times with again := t6 })
    let ((p, h), t4) ← M65.clocked fun _ => confirmation a ty lit isValue w
    let (verdict, t5) ← M65.clocked fun _ => M65.kernelAccepts p h
    times := { times with statement := t4, kernel := t5 }
    if verdict matches .ok _ then return (.shown (r.text ops), if !looks r then .answer else if w matches .run then .run else .evidence, times)
    let ((res, _), t6) ← M65.clocked fun _ => M65.execute e .exact
    return (res, .whole, { times with again := t6 })

end M81
