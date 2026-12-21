import Cleap.Bridge.V20Filter
import Cleap.Meta.PairTarget

/-!
# Cleap.Bridge.V20G3Class: `#logic_g3_class`, the class of step V20.2 by generation (W7)

doc/TASK-V20.md W7, T4, acceptance criterion 2, after Fable's ruling on V20.2. `#logic_g3_class u`
puts the unit `u` in the class of `Cleap.Bridge.V20Filter` or refuses, and emits nothing on a
refusal. Membership is the command succeeding, never a name:

1. the validator, run here on `u`'s body (`u.G`) against the lifter's record of `u`, accepts it
   (the same reading as `validateDecl`: the record by key, the lifter's consumers);
2. the record has the class's shape: one use at `[a]` delegated to a parameter and two at `[j₁]`,
   `[j₂]` delegated to the level (`shapeOK`, by `decide` below);
3. the defining equations `IsFilterL u.L u.G`, `IsFilterG u.G u.M1.L a j₁ j₂ C₁ C₂`,
   `IsCaseBoolL u.M1.L u.M1.G`, `IsCaseBoolG u.M1.G` hold, each field by `rfl`, for contexts `C₁`,
   `C₂` among the two the class knows (keep the recursive result; `cons` the element onto it).

It emits, recorded for the audit: `u.g3Record` and `u.g3Occs` (the record and the occurrences, as
data; definitions, `recordGenerated`), `u.g3Class` (the four equations) and `u.g3Inv` (H3 for `u`:
`∀ n p x, G3Inv u.L a j₁ j₂ n p x`, by `filter_H3` from the validator's acceptance `validate
u.g3Record u.g3Occs = none` and `shapeOK`, both by `decide`), theorems (`recordGeneratedProofs`).
The digits come from the record; the kernel checks them against the equations (`rfl`) and against
the record (`decide`). The whole command runs under `Cleap.Meta.Atomic.atomically`: a refusal, or an
injected failure, leaves nothing.
-/

namespace Cleap.Bridge.V20G3Class

open Lean Meta Elab Command Term
open Cleap.Bridge.Regions (Record Occ Use UseKind Callee FnRef FnBase validate)
open Cleap.Meta.PairGen (findRecord recordOfRun readBodyFull NoRecordCause)


/-- A refusal of `#logic_g3_class`. -/
def refuseG3 {α : Type} (u : Name) (msg : MessageData) : MetaM α :=
  throwError m!"#logic_g3_class: `{u}` is not in the class of step V20.2: {msg}"

/-- The record and the occurrences of `u`'s body as the validator reads them, if it accepts. -/
def acceptedReading (u : Name) : MetaM (Record × List Occ) := do
  let G := u ++ `G
  unless (← getEnv).contains G do refuseG3 u m!"it has no level `{G}`"
  let (k, rec) ← match ← findRecord G with
    | .ok kr => pure kr
    | .error v => refuseG3 u m!"no record by key ({repr v})"
  let r ← match recordOfRun k.unit rec with
    | .ok r => pure r
    | .error c => refuseG3 u m!"no record ({c.text})"
  let (os, _, nr) ← try readBodyFull G rec.consumers
    catch e => refuseG3 u m!"the validator cannot read its body: {e.toMessageData}"
  if let some c := nr then refuseG3 u m!"no record ({c.text})"
  let os := Cleap.Meta.PairGen.renumberLams r os
  if let some why := validate r os then refuseG3 u m!"the validator refuses it: {why}"
  return (r, os)

/-- The class's digits from a record: the parameter's use `[a]` and the level's two `[j₁]`, `[j₂]`,
in the record's order. -/
def digitsOf (u : Name) (r : Record) : MetaM (Nat × Nat × Nat) := do
  unless r.lams.isEmpty do refuseG3 u m!"its record has lifted lambdas"
  let one : Use → Option Nat := fun x => match x.path with | [d] => some d | _ => none
  let params := r.unit.filterMap fun x => match x.kind with
    | .delegate (.param _) => one x | _ => none
  let selfs := r.unit.filterMap fun x => if x.kind == .delegate .self then one x else none
  match params, selfs, r.unit.length with
  | [a], [j₁, j₂], 3 => return (a, j₁, j₂)
  | _, _, _ => refuseG3 u m!"its record is not one use delegated to a parameter and two to the \
      level, each at a one-digit path"

/-- The contexts the class knows, as syntax: keep the recursive result, `cons` the element. -/
def contexts : List (TSyntax `term × TSyntax `term) :=
  let keep : TSyntax `term := Unhygienic.run `(fun _ r => r)
  let cons : TSyntax `term := Unhygienic.run `(_root_.List.L.cons)
  [(keep, cons), (cons, keep), (keep, keep), (cons, cons)]

/-- Elaborates a closed term against a type, failing on any error. -/
def elabClosed (stx : TSyntax `term) (ty : Expr) : TermElabM Expr := do
  let e ← withoutErrToSorry <| Term.elabTermEnsuringType stx ty
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar || e.hasSyntheticSorry then throwError "not fully elaborated"
  return e

/-- A value as a closed term of type `ty`, through its `Repr` (which prints full constructor names):
parsed and elaborated. Nothing rests on the round trip: H3 is stated about the reflected data, and
the kernel decides the validator's acceptance and the shape on it. No `ToExpr` instance is declared,
since one would change how every importing module's `#eval` prints these types. -/
def reflectRepr {α : Type} [Repr α] (x : α) (ty : Expr) : TermElabM Expr := do
  let txt := toString (repr x)
  let stx ← match Parser.runParserCategory (← getEnv) `term txt with
    | .ok stx => pure stx
    | .error e => throwError "internal: the record's text does not parse: {e}"
  elabClosed ⟨stx⟩ ty

/-- Adds a generated definition of data and records it for the audit. -/
def addGenData (n : Name) (ty val : Expr) : MetaM Unit := do
  addDecl (.defnDecl (mkDefinitionValEx n [] ty val .abbrev .safe []))
  if ← Cleap.Meta.Atomic.recordable n then Cleap.Meta.recordGenerated #[n]
  Cleap.Meta.Atomic.checkpoint "decl"

/-- **`#logic_g3_class u`** (step V20.2): see the module's documentation. -/
def g3Class (u : Name) : TermElabM Unit := do
  let (r, os) ← acceptedReading u
  let (a, j₁, j₂) ← digitsOf u r
  unless Cleap.Bridge.V20Filter.shapeOK r a j₁ j₂ do
    refuseG3 u m!"its record does not have the class's shape (`shapeOK`)"
  let nR := u ++ `g3Record
  let nO := u ++ `g3Occs
  let tyO := mkApp (mkConst ``List [0]) (mkConst ``Occ)
  addGenData nR (mkConst ``Record) (← reflectRepr r (mkConst ``Record))
  addGenData nO tyO (← reflectRepr os tyO)
  let uL := mkIdent (u ++ `L)
  let uG := mkIdent (u ++ `G)
  let uM := mkIdent (u ++ `M1 ++ `L)
  let uMG := mkIdent (u ++ `M1 ++ `G)
  let qa := Syntax.mkNumLit (toString a)
  let q₁ := Syntax.mkNumLit (toString j₁)
  let q₂ := Syntax.mkNumLit (toString j₂)
  -- the equations, for the first pair of contexts whose fields hold by `rfl`
  let mut found : Option (Expr × Expr × TSyntax `term × TSyntax `term) := none
  for (c₁, c₂) in contexts do
    let tyStx ← `(∀ {α : Type} [inst : KicsLean.NonDet α],
      Cleap.Bridge.V20Filter.IsFilterL (@$uL α inst) (@$uG α inst) ∧
      Cleap.Bridge.V20Filter.IsFilterG (@$uG α inst) (@$uM α inst) $qa $q₁ $q₂ $c₁ $c₂ ∧
      Cleap.Bridge.V20Filter.IsCaseBoolL (@$uM α inst) (@$uMG α inst) ∧
      Cleap.Bridge.V20Filter.IsCaseBoolG (@$uMG α inst))
    let valStx ← `(fun {α : Type} [inst : KicsLean.NonDet α] => ⟨⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
      ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
        fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
      ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
      ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl,
        fun _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩⟩)
    let saved ← saveState
    try
      let ty ← elabClosed (← `(term| ($tyStx : Prop))) (mkSort 0)
      let val ← elabClosed valStx ty
      found := some (ty, val, c₁, c₂)
      break
    catch _ => saved.restore
  let some (ty, val, _, _) := found |
    refuseG3 u m!"its equations are not the class's (`IsFilterL`, `IsFilterG`, `IsCaseBoolL`, \
      `IsCaseBoolG` by `rfl`, digits {a}, {j₁}, {j₂}, for every context pair the class knows)"
  let nC := u ++ `g3Class
  Cleap.Meta.PairGen.addGenTheorem nC ty val
  let cls := mkIdent nC
  let rI := mkIdent nR
  let oI := mkIdent nO
  let invTyStx ← `(∀ {α : Type} [inst : KicsLean.NonDet α] (n : Nat)
      (p : Cleap.Bridge.V20Filter.Pred α) (x : _root_.List.L α),
      Cleap.Bridge.V20Filter.G3Inv (@$uL α inst) $qa $q₁ $q₂ n p x)
  let invTy ← elabClosed (← `(term| ($invTyStx : Prop))) (mkSort 0)
  let invVal ← elabClosed (← `(fun {α : Type} [inst : KicsLean.NonDet α] =>
      Cleap.Bridge.V20Filter.filter_H3 (@$cls α inst).1 (@$cls α inst).2.1 (@$cls α inst).2.2.1
        (@$cls α inst).2.2.2 (r := $rI) (occs := $oI) (by decide) (by decide))) invTy
  Cleap.Meta.PairGen.addGenTheorem (u ++ `g3Inv) invTy invVal
  logInfo m!"#logic_g3_class {u}: in the class of step V20.2 (digits {a}, {j₁}, {j₂}); \
    {nC}, {u ++ `g3Inv} (H3), from {nR} and {nO}"

/-- `#logic_g3_class u` (step V20.2). -/
syntax (name := logicG3Class) "#logic_g3_class " ident : command

/-- The entry point of `#logic_g3_class`, under the shared rollback wrapper. -/
@[command_elab logicG3Class] def elabLogicG3Class : CommandElab := fun stx => do
  let u := stx[1].getId
  Cleap.Meta.Atomic.atomically <| liftTermElabM <| g3Class u

/-- **The comparison with the class (step V20.2, T4)** on level `G` of unit `u`: the validator's and
production's verdicts, and, only when `#logic_g3_class u` registered `u.g3Inv` (a generated proof)
and the validator accepts `G` in this run, that the production refusal is not needed for this
class, citing H3. Production's verdict stands. -/
def compareLine (G : Name) : MetaM String := do
  let v ← Cleap.Meta.PairGen.validateDecl G
  let p ← Cleap.Meta.PairGen.productionVerdict G
  let txt : Cleap.Meta.PairGen.Verdict → String
    | .accept => "accepts"
    | .refuse _ => "refuses"
    | .noRecord c => s!"has no record ({c.text})"
  let inv := G.getPrefix ++ `g3Inv
  let registered := (Cleap.Meta.generatedProofExt.getState (← getEnv)).contains inv
  let note := match v, p with
    | .accept, .refuse _ =>
      if registered then s!"; refusal not needed for the class of step V20.2 (H3: `{inv}`); \
        production's verdict stands" else "; production's verdict stands"
    | _, _ => ""
  return s!"{G}: the validator {txt v}; production {txt p}{note}"

/-- `#record_compare G`: `compareLine` (step V20.2, T4). Emits nothing. -/
elab "#record_compare " g:ident : command => liftTermElabM do
  logInfo (← compareLine g.getId)

end Cleap.Bridge.V20G3Class
