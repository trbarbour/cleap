import Cleap.Bridge.V23Source
import Cleap.Bridge.V20G3Class

/-!
# Cleap.Bridge.V23Class: the evidence for one unit, and the comparison (steps V23.2 to V23.4)

doc/TASK-V23.md W1, W6 to W9, and the conditions of `doc/NOTE-G3-LIFTER.md` section 6.

**One procedure decides** (`decideUnit`): for a unit it returns the term and the table on which the
obligation holds, or a typed reason to withhold them. It makes the term from the source, writes the arm
from the term, and compares that arm with the one production has. Then it reads the arm back (S5),
checks S1 on the term, and compares the other arms, the matcher and the fuel level with the class's
equations as written.

**`#logic_occurrences u`** then emits, recorded and rolled back together on a failure:

* `u.occTerm`, `u.occOps`: the term and its operations;
* `u.occUnit`: the unit's equations. S4 is the one on `cons`, and the kernel checks it by `rfl`;
* `u.occObl`: the obligation of refusal G3 on that term (`V23Rec.Obl`).

**A disagreement withholds the exception, and nothing else** (W8): the command says so, shows both
terms, emits nothing and succeeds. A unit outside the class, a failed S4 and a declaration that Lean
rejects are errors.

**`#occurrence_compare u`** runs every check on the unit and prints each result, whether or not the
exception holds. The exception answers refusal G3 alone. Production's verdict stands in any case.
-/

namespace Cleap.Bridge.V23Class

open Lean Meta Elab Command Term
open Cleap.Bridge.V20Filter (Pred)
open Cleap.Bridge.V20G3Class (elabClosed addGenData notEvidence?)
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

/-- **The `cons` arm of a level**, as elaborated and before any compilation of its recursion, with its
frame. Nothing in the arm is reduced. -/
def withArm {β : Type} (u : Subject) (k : Frame → Expr → MetaM β) : MetaM β := do
  let some ci := (← getEnv).find? u.G | throwError "there is no level `{u.G}`"
  unless ci.levelParams.isEmpty && (← isDefEq ci.type (mkConst ``LevelTy)) do
    throwError "`{u.G}` doesn't take a supply, a predicate and a list of one element type to such a list"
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

/-! ## The evidence -/

/-- The type of the obligation for a unit, on its data `u.occTerm`, `u.occOps`. -/
def oblType (u : Subject) : TermElabM Expr := do
  let i (n : Name) := mkIdent (u.unit ++ n)
  elabClosed (← `(term| ((∀ {α : Type} [inst : KicsLean.NonDet α],
      Cleap.Bridge.V23Rec.Obl (@$(i `L) α inst) (@$(i `G) α inst) (@$(mkIdent u.matcher) α inst)
        (@$(i `occOps) α inst) $(i `occTerm)) : Prop))) (mkSort 0)

def termType : Expr := mkApp3 (mkConst ``Tm) (quoteCx []) (quoteCx []) (quoteTy .list)

/-- The declarations of the evidence. An error here fails the generation (W8). -/
def prove (u : Subject) (f : Found) : TermElabM Unit := do
  let i (n : Name) := mkIdent (u.unit ++ n)
  addGenData (u.unit ++ `occTerm) termType (quoteTm f.term)
  let opsTy ← elabClosed (← `(term| ((∀ {α : Type} [KicsLean.NonDet α], α →
    Cleap.Bridge.V21Occ.Ops (_root_.List.L α)) : Type 1))) (mkSort 2)
  addGenData (u.unit ++ `occOps) opsTy f.ops
  let (L, G, M) := (i `L, i `G, mkIdent u.matcher)
  let .str m _ := u.matcher | throwError "`{u.matcher}` is not a lifted matcher"
  let MG := mkIdent (m ++ `G)
  let ty ← elabClosed (← `(term| ((∀ {α : Type} [inst : KicsLean.NonDet α],
    Cleap.Bridge.V20Filter.IsFilterL (@$L α inst) (@$G α inst) ∧
    Cleap.Bridge.V23Rec.IsUnitG (@$G α inst) (@$M α inst) (@$(i `occOps) α inst) $(i `occTerm) ∧
    Cleap.Bridge.V20Filter.IsCaseBoolL (@$M α inst) (@$MG α inst) ∧
    Cleap.Bridge.V20Filter.IsCaseBoolG (@$MG α inst)) : Prop))) (mkSort 0)
  let val ← elabClosed (← `(fun {α : Type} [inst : KicsLean.NonDet α] =>
    ⟨⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
    ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
    ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
    ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩⟩)) ty
  Cleap.Meta.PairGen.addGenTheorem (u.unit ++ `occUnit) ty val
  let ty ← oblType u
  let c := i `occUnit
  let val ← elabClosed (← `(fun {α : Type} [inst : KicsLean.NonDet α] =>
    Cleap.Bridge.V23Rec.obl_of (@$c α inst).1 (@$c α inst).2.1 (@$c α inst).2.2.1 (@$c α inst).2.2.2
      (by decide))) ty
  Cleap.Meta.PairGen.addGenTheorem (u.unit ++ `occObl) ty val

/-- **`#logic_occurrences u`**: see the module's documentation. -/
def occurrences (u : Name) : TermElabM Unit := do
  let some u ← subject? u | throwError "#logic_occurrences: `{u}` is not a lifted unit"
  match ← decideUnit u with
  | .error w@(.notClass _) => throwError "#logic_occurrences: `{u.unit}` is {w.message}"
  | .error w => logInfo m!"#logic_occurrences {u.unit}: no evidence is made. {w.message}"
  | .ok f =>
    prove u f
    logInfo m!"#logic_occurrences {u.unit}: {text f.term}, with {f.term.runs.length} runs; \
      the arm written from it is production's, and reads back as it; {u.unit ++ `occObl} (the \
      obligation of G3), from {u.unit ++ `occTerm}, {u.unit ++ `occOps} and {u.unit ++ `occUnit}"

/-- `#logic_occurrences u` (step V23). -/
syntax (name := logicOccurrences) "#logic_occurrences " ident : command

/-- The entry point of `#logic_occurrences`, under the shared rollback wrapper. -/
@[command_elab logicOccurrences] def elabLogicOccurrences : CommandElab := fun stx => do
  let u := stx[1].getId
  Cleap.Meta.Atomic.atomically <| liftTermElabM <| occurrences u

/-- **The exception for a unit**: `none` when it holds. The decision is taken again, for the unit as it
is now; its data must be the data under the unit's name; and theorem `thm` must be a registered
generated proof of this unit's obligation. -/
def noException? (u : Subject) (thm : Name) : TermElabM (Option MessageData) := do
  match ← decideUnit u with
  | .error w => return some w.message
  | .ok f =>
    let is (n : Name) (v : Expr) : MetaM Bool := do
      let some (.defnInfo ci) := (← getEnv).find? (u.unit ++ n) | return false
      return ci.value == v
    unless ← is `occTerm (quoteTm f.term) do return some m!"`{u.unit ++ `occTerm}` is not its term"
    unless ← is `occOps f.ops do return some m!"`{u.unit ++ `occOps}` is not its table of operations"
    return (← notEvidence? thm (← oblType u)).map fun s => m!"{s}"

/-! ## The comparison -/

/-- The checks a level goes through, each apart. Production makes the first two in one pass, and stops
at the first refusal. -/
inductive Check where
  /-- Refusal G3: a recursive call where one written call may stand for several, or two at one supply. -/
  | g3
  /-- Every recursive call has a literal site. -/
  | digits
  /-- The validator, against the lifter's record. -/
  | validator
  deriving DecidableEq, Repr

def Check.text : Check → String
  | .g3 => "G3"
  | .digits => "literal sites"
  | .validator => "the validator"

/-- The supplies of the recursive calls in a body. The supply's place among the arguments is read from the
level's type: production's `recCallSupplies` takes the third, which is a number recursion's. -/
def callSupplies (G : Name) (i : Nat) (e : Expr) : Array Expr :=
  go e #[]
where
  go (e : Expr) (acc : Array Expr) : Array Expr :=
    match e with
    | .app f a =>
      let acc := go a (go f acc)
      if e.getAppFn.isConstOf G && e.getAppNumArgs == i + 1 then acc.push a else acc
    | .lam _ t b _ | .forallE _ t b _ => go b (go t acc)
    | .letE _ t v b _ => go b (go v (go t acc))
    | .mdata _ b | .proj _ _ b => go b acc
    | _ => acc

/-- **Every check on level `G`**, with its refusal. None is skipped because another refuses. -/
def findings (G : Name) : MetaM (List (Check × Option String)) := do
  let some eqDef ← getUnfoldEqnFor? G (nonRec := true) |
    return [(.digits, some "it has no unfolding equation")]
  let (g3, digits) ← forallTelescopeReducing (← inferType (mkConst eqDef)) fun _ b => do
    let some (_, _, r) := b.eq? | return (none, some "its unfolding equation is no equation")
    let r := Cleap.Meta.PairGen.zetaSupplies r
    let arity := (← getConstInfo G).type.getForallBinderNames.length
    let fault ← (← Cleap.Meta.PairGen.recCallFault G arity r).mapM (·.toString)
    let some i ← forallTelescope (← getConstInfo G).type fun xs _ => do
        return (← xs.mapM inferType).findIdx? (·.isConstOf ``KicsLean.Supply) |
      return (fault, none) -- no supply, and no site
    let mut seen : Array (Nat × Expr) := #[]
    let mut sharedAt := none
    let mut loose := none
    for e in callSupplies G i r do
      unless e.isAppOfArity ``Cleap.Supply.site 2 do continue
      let (j, base) := (e.appFn!.appArg!, e.appArg!)
      let d? ← if j.hasLooseBVars || base.hasLooseBVars then pure none
        else pure (← whnf j).rawNatLit?
      match d? with
      | none => loose := some "a recursive call at a supply that isn't a literal site"
      | some d =>
        if seen.contains (d, base) then sharedAt := some s!"two recursive calls at site {d}"
        seen := seen.push (d, base)
    return (fault <|> sharedAt, loose)
  let v ← match ← Cleap.Meta.PairGen.validateDecl G with
    | .accept => pure none
    | .refuse why => pure (some why)
    | .noRecord c => pure (some s!"no record ({c.text})")
  return [(.g3, g3), (.digits, digits), (.validator, v)]

/-- **The outcome**: the first refusal that stands. A granted exception answers G3, and no other. -/
def outcome (granted : Bool) (fs : List (Check × Option String)) : Option (Check × String) :=
  fs.findSome? fun (c, r) => if granted && c = .g3 then none else r.map (c, ·)

/-- The comparison on a unit, given whether the exception holds. -/
def report (G : Name) (no : Option MessageData) : MetaM MessageData := do
  let fs ← findings G
  let line := fs.map fun (c, r) => m!"{c.text} {if r.isNone then "accepts" else "refuses"}"
  let exc := match no with
    | none => m!"the exception to G3 holds"
    | some why => m!"no exception to G3: {why}"
  let out := match outcome no.isNone fs with
    | none => m!"nothing else refuses it"
    | some (c, _) => m!"it would be refused still, by {c.text}"
  return m!"{G}: {MessageData.joinSep line ", "}; {exc}; {out}; production's verdict stands"

/-- `#occurrence_compare u`: every check on the unit, and the exception. Emits nothing. -/
elab "#occurrence_compare " u:ident : command => liftTermElabM do
  let some u ← subject? u.getId | throwError "#occurrence_compare: `{u.getId}` is not a lifted unit"
  logInfo (← report u.G (← noException? u (u.unit ++ `occObl)))

end Cleap.Bridge.V23Class
