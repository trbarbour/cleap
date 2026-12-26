import Cleap.Bridge.M47Reply

/-!
# `#logic_neg_show` with the search run as a program (step M47, private to this directory)

`m47_show e` shows for an answer `e` what `#logic_neg_show e` shows. It has three steps.

1. **Execute.** `Cleap.Bridge.M47Reply.valueReply` or `anyReply` runs on `e` in Lean's interpreter. What it returns is a proposal, and is trusted for nothing.
2. **Convert.** The proposal becomes a literal of the record's type.
3. **Confirm.** Lean's kernel checks that everything in the record holds of `e` itself (`ValueHolds`, `AnyHolds`). Only then is anything shown.

Where a step fails, `#logic_neg_show e` runs instead, unchanged. A proposal that the kernel refuses is reported beside that, with the part that is wrong.
-/

open Lean Meta Elab Command
open Cleap.Bridge
open Cleap.Bridge.NegTable
open Cleap.Bridge.M47Reply

namespace M47

/-! ## Literals -/

open Cleap.Source (Ty Val Rel)

deriving instance ToExpr for Ty
deriving instance ToExpr for LeastPoint.Step
deriving instance ToExpr for SumFibre.End
deriving instance ToExpr for SumFibre.Piece
deriving instance ToExpr for AbsCases.CertX
deriving instance ToExpr for ValRule.LineCert
deriving instance ToExpr for ValRule.ValCert
deriving instance ToExpr for AbsCases.RootX
deriving instance ToExpr for ValRule.ValRoot
deriving instance ToExpr for Listing
instance {α β : Type} [ToExpr α] [ToExpr β] : ToExpr (α ⊕ β) :=
  ⟨fun | .inl a => mkApp3 (mkConst ``Sum.inl [0, 0]) (toTypeExpr α) (toTypeExpr β) (toExpr a) | .inr b => mkApp3 (mkConst ``Sum.inr [0, 0]) (toTypeExpr α) (toTypeExpr β) (toExpr b),
    mkApp2 (mkConst ``Sum [0, 0]) (toTypeExpr α) (toTypeExpr β)⟩
instance : ToExpr ValRule.libXV.Root := inferInstanceAs (ToExpr (AbsCases.RootX ⊕ ValRule.ValRoot))
instance : ToExpr ValRule.libXV.Cert := inferInstanceAs (ToExpr (AbsCases.CertX ⊕ ValRule.ValCert))
deriving instance ToExpr for Gaps
deriving instance ToExpr for Status
deriving instance ToExpr for SelectionLaw
deriving instance ToExpr for Provenance
deriving instance ToExpr for AnyStatus

def valExpr : {a : Ty} → Val a → Expr
  | a, .bot => mkApp (mkConst ``Val.bot) (toExpr a)
  | _, .zero => mkConst ``Val.zero
  | _, .one => mkConst ``Val.one
  | _, .pair (a := a) (b := b) v w => mkApp4 (mkConst ``Val.pair) (toExpr a) (toExpr b) (valExpr v) (valExpr w)
  | _, .nzero => mkConst ``Val.nzero
  | _, .succ v => mkApp (mkConst ``Val.succ) (valExpr v)

instance {a : Ty} : ToExpr (Val a) := ⟨valExpr, mkApp (mkConst ``Val) (toExpr a)⟩

deriving instance ToExpr for Rel
deriving instance ToExpr for ValRule.OutWhy
deriving instance ToExpr for ValRule.AtomAt
deriving instance ToExpr for ValRule.PieceAt
deriving instance ToExpr for ValRule.Reason
deriving instance ToExpr for Diff.Origin
deriving instance ToExpr for Diff.Edge
deriving instance ToExpr for LeastPoint.Row
deriving instance ToExpr for LeastPoint.Open
deriving instance ToExpr for ValueAnswer.Unread
deriving instance ToExpr for AnyWitness.Why
deriving instance ToExpr for KicsLean.Graph.CutCause
deriving instance ToExpr for KicsLean.Graph.CutEvent
deriving instance ToExpr for ValueDetail
deriving instance ToExpr for AnyDetail
deriving instance ToExpr for Reply

/-! ## What is run -/

/-- A part of a proposal that a control makes wrong. -/
inductive Spoil where
  | no | value | source | status | cut | detail | leftOut
  deriving DecidableEq, Repr

def Spoil.all : List Spoil := [.value, .source, .status, .cut, .detail, .leftOut]
def Spoil.name (s : Spoil) : String := ((reprStr s).splitOn ".").getLast!

def more : List Nat → List Nat
  | [] => [1]
  | n :: ns => (n + 1) :: ns

def otherCuts (j : Nat) (cs : List KicsLean.Graph.CutEvent) : List KicsLean.Graph.CutEvent := if cs.isEmpty then [⟨.fuel, j, none⟩] else []

def otherRule : Option AbsCases.RootX → Option AbsCases.RootX
  | some .parity => some .freeN
  | _ => some .parity

/-- A wrong reply. Where a reply has no such part, it stays as it is. -/
def Spoil.ofValue (s : Spoil) (r : ValueReply) : ValueReply := match s with
  | .no => r
  | .value => { r with status := match r.status with
      | .hasResult v us => .hasResult (v + 1) us
      | .certified (.inr (.guardsClash g us)) l => .certified (.inr (.guardsClash (g + 1) us)) l
      | st => st }
  | .source => { r with status := match r.status with
      | .hasResult v us => .hasResult v (more us)
      | .certified (.inr _) l => .certified (.inl .fail) l
      | .certified (.inl _) l => .certified (.inr .valueGuard) l
      | st => st }
  | .status => { r with status := match r.status with | .noRule => .excluded | _ => .noRule }
  | .cut => { r with cuts := otherCuts r.round r.cuts }
  | .detail => { r with detail := match r.detail with
      | .unread .value => .unread .result
      | _ => .unread .value }
  | .leftOut => { r with leftOut := otherRule r.leftOut }

def Spoil.ofAny {a : Ty} (s : Spoil) (r : AnyReply a) : AnyReply a := match s with
  | .no => r
  | .value => { r with status := match r.status with
      | .hasResult _ p => .hasResult .bot p
      | .absent (.inr (.guardsClash g us)) => .absent (.inr (.guardsClash (g + 1) us))
      | st => st }
  | .source => { r with status := match r.status with
      | .hasResult v .supplied => .hasResult v (.generated .oneUnknown)
      | .hasResult v _ => .hasResult v .supplied
      | .absent (.inr _) => .absent (.inl .fail)
      | .absent (.inl _) => .absent (.inr .valueGuard)
      | st => st }
  | .status => { r with status := match r.status with | .noRule => .unattainable | _ => .noRule }
  | .cut => { r with cuts := otherCuts r.round r.cuts }
  | .detail => { r with detail := match r.detail with
      | .why .climbing => .why .result
      | _ => .why .climbing }
  | .leftOut => { r with leftOut := otherRule r.leftOut }

/-- What the program returns. The record is there already; its message and its literal are made when they are asked for, so that a clock can tell them apart. -/
structure Shown where
  text : Unit → String
  literal : Unit → Expr
  spoiled : Bool

section
open KicsLean (Program)
variable {Γ : Cleap.Source.Ctx} {a : Ty} {ck : TableChecker ValRule.libXV} {q : NegQuery Γ a} {tbl : Table ValRule.libXV.Root}
  {α β : Type} [KicsLean.NonDet α] [KicsLean.Normalize α] [KicsLean.Semantics α β]
  [KicsLean.Simulates α β] [KicsLean.TermTyping α β] [KicsLean.BranchTerm α β] {P : Program α}

def showValue (s : Spoil) (ops : List String) {req : Request q.body} {rep : RunReport q.S P} (ans : Answer ck q tbl req β rep) : Shown :=
  let r := valueReply ans
  let r' := s.ofValue r
  ⟨fun _ => valueText ops r', fun _ => toExpr r', decide (r' ≠ r)⟩

def showAny (s : Spoil) (ops : List String) {req : AnyRequest q.body} {rep : RunReport q.S P} (ans : AnyAnswer ck q tbl req β rep) : Shown :=
  let r := anyReply ans
  let r' := s.ofAny r
  ⟨fun _ => anyText ops r', fun _ => toExpr r', decide (r' ≠ r)⟩
end

deriving instance ToExpr for Spoil

/-! ## The generated definitions get code -/

/-- The definitions that `e` runs and that have no code, each after those that it uses. The library has code, and `#logic_neg_table` makes none. -/
def withoutCode (e : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let rec visit : Nat → Name → NameSet × Array Name → MetaM (NameSet × Array Name)
    | 0, _, s => return s
    | fuel + 1, n, (seen, out) => do
      if seen.contains n then return (seen, out)
      let seen := seen.insert n
      let some (.defnInfo d) := env.find? n | return (seen, out)
      if (IR.findEnvDecl env n).isSome || env.isProjectionFn n || (Match.Extension.getMatcherInfo? env n).isSome || (← isProp d.type) then return (seen, out)
      if ← forallTelescope d.type fun _ b => return (← whnf b).isSort then return (seen, out)

      let (seen, out) ← d.value.getUsedConstants.foldlM (init := (seen, out)) fun s m => visit fuel m s
      return (seen, out.push n)
  return (← e.getUsedConstants.foldlM (init := ({}, #[])) fun s n => visit 10000 n s).2

/-- **`e` over compiled copies of those definitions.** Lean 4.36 looks for the compiled form of an imported definition only in its own module, so a definition
of another file can't get code later, and a copy can. The kernel accepts each copy, which is the same term. -/
def compiled (e : Expr) : MetaM Expr := do
  let ns ← withoutCode e
  let copy (n : Name) : Name := `_m47 ++ n
  let names : NameSet := ns.foldl (·.insert ·) {}
  let over (x : Expr) : Expr := x.replace fun | .const n ls => if names.contains n then some (.const (copy n) ls) else none | _ => none
  for n in ns do
    let d ← getConstInfoDefn n
    addDecl (.defnDecl { d with name := copy n, type := over d.type, value := over d.value, all := [copy n] })
    compileDecls #[copy n]
  return over e

/-! ## The command -/

/-- Microseconds of each step. -/
structure Times where
  elaborate : Nat := 0
  code : Nat := 0
  run : Nat := 0
  /-- The literal and the message. -/
  convert : Nat := 0
  /-- The statement, and its proof without a check. -/
  state : Nat := 0
  kernel : Nat := 0

def Times.text (t : Times) : String := " ".intercalate ([t.elaborate, t.code, t.run, t.convert, t.state, t.kernel].map toString)

/-- The argument is a function, so that nothing of it runs before the clock does. -/
@[noinline] def clocked {m : Type → Type} [Monad m] [MonadLiftT BaseIO m] {α : Type} (act : Unit → m α) : m (α × Nat) := do
  let t0 ← (IO.monoNanosNow : BaseIO Nat)
  let x ← act ()
  let t1 ← (IO.monoNanosNow : BaseIO Nat)
  return (x, (t1 - t0) / 1000)

/-- How the kernel confirms: it decides each part, or it compares the function's reply with the record. -/
inductive Way where
  | parts | equation
  deriving DecidableEq, Repr

/-- What the run of a command gave. -/
inductive Result where
  | shown (text : String)
  /-- The search didn't run as a program. -/
  | notRun (why : MessageData)
  /-- The kernel refuses the record; the parts that are wrong. -/
  | refused (parts : List String)

/-- The answer, elaborated as `#logic_neg_show` does it. -/
def answer (e : Term) : TermElabM (Expr × Expr × Bool) := do
  let a ← Term.withoutErrToSorry do
    let a ← Term.elabTerm e none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars a
  let ty := (← instantiateMVars (← inferType a)).headBeta
  let isValue := ty.isAppOf ``Answer
  unless isValue || ty.isAppOf ``AnyAnswer do throwError "`{a}` is not an answer: {ty}"
  return (a, ty, isValue)

unsafe def runShown (e : Expr) : MetaM Shown := evalExpr Shown (mkConst ``Shown) e

/-- The kernel's verdict on a closed proposition with this proof. The environment isn't changed. -/
def accepts (type value : Expr) : MetaM Bool := do
  let env ← getEnv
  match env.addDeclCore 0 0 (.thmDecl { name := `_m47, levelParams := [], type, value }) none with
  | .error _ => return false
  | .ok made =>
    let axioms ← try setEnv made; collectAxioms `_m47 finally setEnv env
    unless axioms.all fun x => x == ``propext || x == ``Quot.sound do throwError "another axiom: {axioms}"
    return true

/-- An equation by its type's instance, as `NegTableGen.kernelDecides` has it. -/
def decided (p : Expr) : MetaM Expr := do
  let inst ← match p.eq? with
    | some (T, a, b) => pure (mkApp2 (← synthInstance (← mkAppM ``DecidableEq #[T])) a b)
    | none => synthInstance (← mkAppM ``Decidable #[p])
  return mkApp3 (mkConst ``of_decide_eq_true) p inst (← mkEqRefl (mkConst ``true))

/-- **The confirmation**: the statement, and its proof without a check yet. -/
def confirmation (way : Way) (a lit : Expr) (isValue : Bool) : MetaM (Expr × Expr) := do
  let p ← mkAppM (if isValue then ``ValueHolds else ``AnyHolds) #[a, lit]
  match way with
  | .parts => return (p, mkApp3 (mkConst ``of_decide_eq_true) p (← mkAppM (if isValue then ``valueDecides else ``anyDecides) #[a, lit]) (← mkEqRefl (mkConst ``true)))
  | .equation =>
    let h ← mkAppM (if isValue then ``valueReply else ``anyReply) #[a]
    let eq := mkApp3 (mkConst ``Eq [1]) (← inferType lit) h lit
    return (p, ← mkAppM (if isValue then ``ValueHolds.of_eq else ``AnyHolds.of_eq) #[← mkExpectedTypeHint (← mkEqRefl lit) eq])

/-- Which parts of a refused record are wrong: each is decided by itself. -/
def wrongParts (a lit : Expr) (isValue : Bool) : MetaM (List String) := do
  let part (f : Name) : MetaM Expr := mkAppM (``Reply ++ f) #[lit]
  let outcome ← mkAppM ``AnswerG.outcome #[a]
  let rep := (← inferType a).headBeta.appArg!
  let parts : List (String × MetaM Expr) := [
    ("round", do mkEq (← mkAppM ``RunReport.j #[rep]) (← part `round)),
    ("cuts", do mkEq (← mkAppM ``AnswerG.cuts #[a]) (← part `cuts)),
    ("status", do mkEq (← mkAppM ``OutcomeG.status #[outcome]) (← part `status)),
    ("detail", do mkAppM (if isValue then ``ValueDetail.Holds else ``AnyDetail.Holds) #[outcome, ← part `detail]),
    ("left out", do mkAppM ``LeftOut #[← mkAppM (if isValue then ``AnyWitness.outcomeLeftOut else ``AnyWitness.outcomeAnyLeftOut) #[outcome], ← part `leftOut])]
  let mut out := []
  for (name, p) in parts do
    let p ← p
    unless ← accepts p (← decided p) do out := out ++ [name]
  return if out.isEmpty then ["something shown is missing"] else out

/-- **One request**: run, convert, confirm. The environment is left as it was, whatever happens. With `proposeOnly` it stops before the kernel, for the
clock alone: nothing may be shown then. -/
unsafe def execute (e : Term) (way : Way) (spoil : Spoil) (proposeOnly : Bool := false) : TermElabM (Result × Times × Bool) :=
  -- the recursion depth that `#logic_neg_show` gives itself
  withOptions (fun o => maxRecDepth.set o (max (maxRecDepth.get o) NegTableGen.showDepth)) do
  let env ← getEnv
  let ((a, ty, isValue), t1) ← clocked fun _ => answer e
  let ops ← NegTableGen.operandNames ty.getAppArgs
  let program ← mkAppM (if isValue then ``showValue else ``showAny) #[toExpr spoil, toExpr ops, a]
  let ran : Except MessageData ((String × Expr) × Bool × Nat × Nat × Nat) ← tryCatchRuntimeEx (do
      let (program, t2) ← clocked fun _ => compiled program
      let (x, t3) ← clocked fun _ => runShown program
      let (made, t4) ← clocked fun _ => return (x.text (), x.literal ())
      return Except.ok (made, x.spoiled, t2, t3, t4))
    fun x => return Except.error x.toMessageData
  setEnv env
  match ran with
  | .error why => return (.notRun why, { elaborate := t1 }, false)
  | .ok ((text, literal), spoiled, t2, t3, t4) =>
    let ((p, h), t5) ← clocked fun _ => confirmation way a literal isValue
    if proposeOnly then return (.shown text, ⟨t1, t2, t3, t4, t5, 0⟩, spoiled)
    let (ok, t6) ← clocked fun _ => accepts p h
    let times : Times := ⟨t1, t2, t3, t4, t5, t6⟩
    if ok then return (.shown text, times, spoiled)
    return (.refused (← wrongParts a literal isValue), times, spoiled)

/-- The command. -/
unsafe def showElab (e : Term) (way : Way := .equation) (spoil : Spoil := .no) : CommandElabM Unit := do
  match (← liftTermElabM (execute e way spoil)).1 with
  | .shown text => logInfo text
  | .notRun why => do logInfo m!"the search doesn't run as a program: {why}"; elabCommand (← `(#logic_neg_show $e))
  | .refused parts => do logWarning m!"the kernel refuses what the program returned: {", ".intercalate parts}"; elabCommand (← `(#logic_neg_show $e))

syntax "m47_show " term : command

@[command_elab «commandM47_show_»] unsafe def elabM47Show : CommandElab := fun stx => showElab ⟨stx[1]⟩

end M47
