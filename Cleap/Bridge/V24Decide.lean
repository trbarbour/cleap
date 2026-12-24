import Cleap.Bridge.V23Source
import Cleap.Bridge.V21Read
import Cleap.Bridge.V24Evidence
import Cleap.Bridge.V33Statement

/-!
# Cleap.Bridge.V24Decide: the one procedure behind the exception to refusal G3 (steps V23.2 to V23.4, V24.3)

doc/TASK-V24.md S6 and `doc/NOTE-G3-LIFTER.md` section 6. **One procedure decides** (`decideUnit`): for a
unit it returns the term and the table on which the obligation holds, or a typed reason to withhold them.
It makes the term from the source, writes the arm from the term, and compares that arm with the one
production has. Then it reads the arm back (S5), checks S1 on the term, and compares the other arms, the
matcher and the fuel level with the class's equations as written. `noException?` asks it again, for the
unit as it is now, before a theorem counts as the unit's evidence.

This module and what it imports hold no command that prints on a unit, no fixture and no test. The
commands are in `Cleap.Bridge.V23Class`.
-/

namespace Cleap.Bridge.V24Decide

open Lean Meta Elab Term
open Cleap.Bridge.V20Filter (Pred)
open Cleap.Bridge.V24Evidence (elabClosed notEvidence?)
open Cleap.Bridge.V23Term
open Cleap.Bridge.V23Arm

/-! ## The unit -/

/-- The type of a level of the class. -/
abbrev LevelTy : Type 1 := ∀ {α : Type} [KicsLean.NonDet α],
  (KicsLean.Supply → Pred α → _root_.List.L α → _root_.List.L α) → Nat → KicsLean.Supply → Pred α →
    _root_.List.L α → _root_.List.L α

/-- The type of a unit's fuel levels. -/
abbrev FuelTy : Type 1 := ∀ {α : Type} [KicsLean.NonDet α],
  Nat → KicsLean.Supply → Pred α → _root_.List.L α → _root_.List.L α

/-- What is examined: a unit's prefix, the source it was lifted from, and its matcher. -/
structure Subject where
  unit : Name
  source : Name
  matcher : Name

def Subject.G (u : Subject) : Name := u.unit ++ `G

/-- The unit `u.L` as the lifter recorded it. -/
def subject? (u : Name) : CoreM (Option Subject) := do
  let some (src, _) := (Cleap.Meta.liftedFunExt.getState (← getEnv)).toList.find? (·.2.lift == u ++ `L)
    | return none
  return some ⟨u, src, u ++ `M1 ++ `L⟩

/-- Why a unit's level isn't of the class's form; `none` when it is. -/
def misfit? (u : Subject) : MetaM (Option String) := do
  let some ci := (← getEnv).find? u.G | return some s!"there is no level `{u.G}`"
  if ci.levelParams.isEmpty && (← isDefEq ci.type (mkConst ``LevelTy)) then return none
  return some s!"`{u.G}` doesn't take a supply, a predicate and a list of one element type to such a list"

/-- **The `cons` arm of a level**, as elaborated and before any compilation of its recursion, with its
frame. Nothing in the arm is reduced. -/
def withArm {β : Type} (u : Subject) (k : Frame → Expr → MetaM β) : MetaM β := do
  if let some why ← misfit? u then throwError "{why}"
  let some info := Elab.Structural.eqnInfoExt.find? (← getEnv) u.G |
    throwError "`{u.G}` is not a structural recursion"
  lambdaBoundedTelescope info.value 7 fun xs b => do
    let #[α, inst, k', lvl, s, p, x] := xs | throwError "`{u.G}` isn't written with its seven parameters"
    let some m ← matchMatcherApp? b |
      throwError "the body of `{u.G}` is not a match on its list"
    unless m.discrs == #[x] && m.remaining.isEmpty do
      throwError "the body of `{u.G}` is not a match on its list, and nothing else"
    let β ← inferType x
    withLocalDeclD `h α fun h => withLocalDeclD `t β fun t => do
      let arm ← V23Source.altAt m b #[mkApp3 (mkConst ``_root_.List.L.cons) α h t]
      k { G := u.G, M := u.matcher, α, inst, k := k', lvl, s, p, h, t } arm

/-- The value of a term at a frame: the right side of S4. -/
def _root_.Cleap.Bridge.V23Arm.Frame.value (F : Frame) (T : OpTab) (e : Tm [] [] .list) :
    MetaM Expr := do
  let R := .lam `s (mkConst ``KicsLean.Supply) (mkAppN (mkConst F.G)
    #[F.α, F.inst, F.k, F.lvl, .bvar 0, F.p, F.t]) .default
  let M := mkApp3 (mkConst F.M) F.α F.inst F.lvl
  let A := mkAppN (mkConst ``V23Rec.algF) #[F.α, R, M, F.quoteOps T, F.p, F.h, F.s]
  let β := F.ty .list
  let nil := mkApp (mkConst ``Env.nil) (mkApp2 (mkConst ``Sem) (F.ty .bool) β)
  return mkAppN (mkConst ``den) #[F.ty .bool, β, A, quoteCx [], quoteCx [], quoteTy .list, nil, nil,
    quoteTm e]

/-- **S4 at a frame**: whether the kernel takes the term's value and an arm for one. -/
def _root_.Cleap.Bridge.V23Arm.Frame.s4 (F : Frame) (T : OpTab) (e : Tm [] [] .list) (arm : Expr) :
    MetaM Bool := do
  ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) (← F.value T e) arm)

/-! ## The decision -/

/-- Why the exception to refusal G3 is withheld from a unit. Expressions are held as printed text: a
message in a data type would bring `Classical.choice` into the lemmas Lean generates for it. -/
inductive Withheld where
  /-- The unit or its source is outside the class, or beyond a limit of the analysis. -/
  | notClass (why : String)
  /-- The arm written from the term is not the one production has. -/
  | otherArm (e : Tm [] [] .list) (emitted arm : String)
  /-- The two readings differ: the term made from the source, and the one read from the arm. -/
  | otherTerm (e read : Tm [] [] .list)
  | otherOps (e : Tm [] [] .list)
  | unreadable (e : Tm [] [] .list) (why : String)
  /-- S1 fails: two runs that no selection separates have one site. -/
  | shared (e : Tm [] [] .list)

def Withheld.message : Withheld → MessageData
  | .notClass why => m!"outside the class: {why}"
  | .otherArm e a b => m!"the arm written from its term is not production's.\nTerm: {text e}\n\
      Written: {a}\nProduction's: {b}"
  | .otherTerm e e' => m!"the two readings differ.\nFrom the source: {text e}\nFrom the arm: {text e'}"
  | .otherOps e => m!"the two readings have one term and different operations.\nTerm: {text e}"
  | .unreadable e why => m!"its arm can't be read: {why}.\nFrom the source: {text e}"
  | .shared e => m!"two of its runs on one path have one site.\nTerm: {text e}"

/-- The kind of a reason, for the tests. -/
def Withheld.kind : Withheld → String
  | .notClass _ => "outside the class"
  | .otherArm .. => "another arm"
  | .otherTerm .. => "another term"
  | .otherOps _ => "other operations"
  | .unreadable .. => "unreadable"
  | .shared _ => "shared on a path"

/-- What the obligation is made from. The table is over the frame of the unit. -/
structure Found where
  term : Tm [] [] .list
  /-- `fun α inst h => Ops.ofLists …`. -/
  ops : Expr

/-- S5 as a decision: why an arm withholds the exception, if it does. -/
def readBack (F : Frame) (arm : Expr) (e : Tm [] [] .list) (T : OpTab) : MetaM (Option Withheld) := do
  match F.roundTrip arm e T with
  | .ok .same => return none
  | .ok (.otherTerm e') => return some (.otherTerm e e')
  | .ok .otherOps => return some (.otherOps e)
  | .error why => return some (.unreadable e (← (← addMessageContextFull why).toString))

/-- **The decision on an arm**, given the term and the table from the source: the arm is the one written
from the term, it reads back as that term, and S1 holds. -/
def decideArm (F : Frame) (arm : Expr) (e : Tm [] [] .list) (T : OpTab) : MetaM (Option Withheld) := do
  let emitted ← ofExcept (F.emit T e)
  let text (x : Expr) : MetaM String := do (← addMessageContextFull m!"{x}").toString
  -- the reading first: it says where the two differ
  if let some w ← readBack F arm e T then return some w
  unless emitted == strip arm do return some (.otherArm e (← text emitted) (← text arm))
  if let some w ← readBack F emitted e T then return some w
  unless e.once do return some (.shared e)
  return none

/-- **The one procedure**: the evidence's data for a unit, or why the exception is withheld. -/
def decideUnit (u : Subject) : MetaM (Except Withheld Found) := withoutModifyingEnv do
  try
    withArm u fun F arm => do
      let (e, T) ← V23Source.sourceTerm u.source F.α F.h
      if let some w ← decideArm F arm e T then return .error w
      -- the rest of what runs, as written: the other arms, the matcher, the fuel level
      V21Read.checkArms u.G F.α F.inst
      V21Read.checkMatcher u.G u.matcher F.α F.inst
      let L := u.unit ++ `L
      let some ci := (← getEnv).find? L | throwError "there is no `{L}`"
      unless ← isDefEq ci.type (mkConst ``FuelTy) do
        throwError "`{L}` doesn't take a supply, a predicate and a list, in this order"
      if let some why ← V21Read.fuelFault u.unit then
        throwError "its fuel level may make another call than its one: {why}"
      return .ok { term := e, ops := ← mkLambdaFVars #[F.α, F.inst, F.h] (F.quoteOps T) }
  catch ex => return .error (.notClass (← ex.toMessageData.toString))

/-! ## The exception -/

/-- **The calls of a term with their sites**, in the order in which `Cleap.Bridge.V23Arm.emit` writes them: the
matcher's arms before what it selects on. The second part says whether a call is the recursion's. -/
def sites : {Γ Δ : Cx} → {a : Ty} → Tm Γ Δ a → List (Nat × Bool)
  | _, _, _, .call d => [(d, true)]
  | _, _, _, .ask d => [(d, false)]
  | _, _, _, .bind c e | _, _, _, .delay c e => sites c ++ sites e
  | _, _, _, .select c e₁ e₂ => sites e₁ ++ sites e₂ ++ sites c
  | _, _, _, .read _ | _, _, _, .run _ | _, _, _, .op0 _ => []
  | _, _, _, .op1 _ x => sites x
  | _, _, _, .op2 _ x y => sites x ++ sites y

/-- What a unit's obligation is about: its functions, and its data `u.occOps` and `u.occTerm`. -/
def Subject.target (u : Subject) : V33Statement.Target where
  fuel := u.unit ++ `L
  level := u.G
  matcher := u.matcher
  table := u.unit ++ `occOps
  term := u.unit ++ `occTerm

/-- The type of the obligation for a unit. It is made from the names alone, by a template that Lean has elaborated in
a module of its own (step V33): what is in scope here can't make it a statement about another unit. -/
def oblType (u : Subject) : TermElabM Expr := V33Statement.statement u.target

/-- An obligation with the data it is about, as `g3_obligation%` hands it over (step V26.1). -/
def stated (f : Found) (statement : Expr) : MetaM Expr := do
  mkAppM ``Cleap.Meta.PairGen.G3Stated #[quoteTm f.term, f.ops, toExpr (sites f.term), statement]

/-- **What has to be proved for a unit, and what was read of it**; throws why nothing would do. The decision is taken again, for the
unit as it is now, and its data must be the data under the unit's name. This function is trusted
(`PairGen.G3Checker.obligation`): a theorem of the type that it gives lifts refusal G3 for the unit. -/
def reading (u : Subject) : TermElabM (Found × Expr) := do
  match ← decideUnit u with
  | .error w => throwError w.message
  | .ok f =>
    let is (n : Name) (v : Expr) : MetaM Bool := do
      let some (.defnInfo ci) := (← getEnv).find? (u.unit ++ n) | return false
      return ci.value == v
    unless ← is `occTerm (quoteTm f.term) do throwError "`{u.unit ++ `occTerm}` is not its term"
    unless ← is `occOps f.ops do throwError "`{u.unit ++ `occOps}` is not its table of operations"
    return (f, ← oblType u)

/-- The statement alone, for the comparison. -/
def obligation (u : Subject) : TermElabM Expr := return (← reading u).2

/-- **The exception for a unit**: `none` when theorem `thm` is a registered generated proof of the unit's
obligation. -/
def noException? (u : Subject) (thm : Name) : TermElabM (Option MessageData) := do
  try
    return (← notEvidence? thm (← obligation u)).map fun why => m!"{why}"
  catch e => return some e.toMessageData

end Cleap.Bridge.V24Decide
